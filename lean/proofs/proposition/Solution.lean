-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Information.SeparableWassersteinComparisonRefutation

open D5.S3.Quantum.Information.SeparableWassersteinComparisonRefutation
  (quantumSquared separableSquared)
open D5.S3.Quantum.QuantumChannels.QubitWassersteinCouplings (couplings)

open private rho sigma observables observables_hermitian rho_density sigma_density
  self_inf_upper quantum_inf_upper separable_inf_lower quantum_self_nonneg
  from D5.S3.Quantum.Information.SeparableWassersteinComparisonRefutation

-- Use the two concrete mixed states behind the upstream refutation.
private theorem rho_mixed : rho * rho ≠ rho := by
  intro h
  have h00 := congrArg (fun A : TothPitrik.Mat 4 => A 0 0) h
  norm_num [rho, Matrix.diagonal_mul_diagonal] at h00

private theorem sigma_mixed : sigma * sigma ≠ sigma := by
  intro h
  have h00 := congrArg (fun A : TothPitrik.Mat 4 => A 0 0) h
  norm_num [sigma, Matrix.diagonal_mul_diagonal] at h00

-- Target orders marginals by the retained tensor factor. The cited coupling
-- has the same ordered marginals after reversing its transpose-fixed inputs.
private theorem quantumSquared_swap {d N : ℕ} (H : Fin N → TothPitrik.Mat d)
    (ρ σ : TothPitrik.Mat d) (hρ : ρ.transpose = ρ) (hσ : σ.transpose = σ) :
    TothPitrik.quantumSquared H ρ σ = quantumSquared H σ ρ := by
  unfold TothPitrik.quantumSquared TothPitrik.quantumCouplings quantumSquared couplings
  rw [hρ, hσ] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  have hρ : rho.transpose = rho := by simp only [rho, Matrix.diagonal_transpose]
  have hσ : sigma.transpose = sigma := by simp only [sigma, Matrix.diagonal_transpose]
  have comparison :=
    conjecture 4 3 observables observables_hermitian sigma rho
      sigma_density rho_density sigma_mixed rho_mixed
  unfold TothPitrik.modifiedSeparableSquared TothPitrik.modifiedQuantumSquared at comparison
  rw [quantumSquared_swap observables sigma rho hσ hρ,
    quantumSquared_swap observables sigma sigma hσ hσ,
    quantumSquared_swap observables rho rho hρ hρ] at comparison
  change separableSquared observables rho sigma -
      (separableSquared observables sigma sigma + separableSquared observables rho rho) / 2 ≤
    quantumSquared observables rho sigma -
      (quantumSquared observables sigma sigma + quantumSquared observables rho rho) / 2
    at comparison
  have crossLower := separable_inf_lower
  have sigmaSelfUpper := self_inf_upper true
  have rhoSelfUpper := self_inf_upper false
  change separableSquared observables sigma sigma ≤ 17 / 16 at sigmaSelfUpper
  change separableSquared observables rho rho ≤ 17 / 16 at rhoSelfUpper
  have crossUpper := quantum_inf_upper
  have rhoSelfNonneg := quantum_self_nonneg rho_density
  have sigmaSelfNonneg := quantum_self_nonneg sigma_density
  linarith
