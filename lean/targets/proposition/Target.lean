import Mathlib

open scoped BigOperators ComplexOrder Kronecker

abbrev TothPitrik.Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev TothPitrik.Coupling (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def TothPitrik.IsDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Prop :=
  A.PosSemidef ∧ A.trace = 1

open TothPitrik (Mat Coupling IsDensity)

noncomputable def TothPitrik.firstMarginal {d : ℕ} (γ : Coupling d) : Mat d :=
  fun i j => ∑ b, γ (i, b) (j, b)

noncomputable def TothPitrik.secondMarginal {d : ℕ} (γ : Coupling d) : Mat d :=
  fun i j => ∑ a, γ (a, i) (a, j)

def TothPitrik.IsSeparable {d : ℕ} (γ : Coupling d) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (A B : Fin m → Mat d),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    (∀ k, IsDensity (A k) ∧ IsDensity (B k)) ∧
    γ = ∑ k, (p k : ℂ) • (A k ⊗ₖ B k)

open TothPitrik (firstMarginal secondMarginal IsSeparable)

noncomputable def TothPitrik.quantumCouplings {d : ℕ} (ρ σ : Mat d) :
    Set (Coupling d) :=
  {γ | IsDensity γ ∧ firstMarginal γ = ρ.transpose ∧ secondMarginal γ = σ}

noncomputable def TothPitrik.separableCouplings {d : ℕ} (ρ σ : Mat d) :
    Set (Coupling d) :=
  {γ | IsDensity γ ∧ IsSeparable γ ∧ secondMarginal γ = σ ∧ firstMarginal γ = ρ}

noncomputable def TothPitrik.quantumCost {d N : ℕ} (H : Fin N → Mat d)
    (γ : Coupling d) : ℝ :=
  (((1 / 2 : ℂ) • ∑ n, ((H n).transpose ⊗ₖ 1 - 1 ⊗ₖ H n) ^ 2) * γ).trace.re

noncomputable def TothPitrik.separableCost {d N : ℕ} (H : Fin N → Mat d)
    (γ : Coupling d) : ℝ :=
  (((1 / 2 : ℂ) • ∑ n, (H n ⊗ₖ 1 - 1 ⊗ₖ H n) ^ 2) * γ).trace.re

noncomputable def TothPitrik.quantumSquared {d N : ℕ} (H : Fin N → Mat d)
    (ρ σ : Mat d) : ℝ :=
  sInf (TothPitrik.quantumCost H '' TothPitrik.quantumCouplings ρ σ)

noncomputable def TothPitrik.separableSquared {d N : ℕ} (H : Fin N → Mat d)
    (ρ σ : Mat d) : ℝ :=
  sInf (TothPitrik.separableCost H '' TothPitrik.separableCouplings ρ σ)

noncomputable def TothPitrik.modifiedQuantumSquared {d N : ℕ}
    (H : Fin N → Mat d) (ρ σ : Mat d) : ℝ :=
  TothPitrik.quantumSquared H ρ σ -
    (TothPitrik.quantumSquared H ρ ρ + TothPitrik.quantumSquared H σ σ) / 2

noncomputable def TothPitrik.modifiedSeparableSquared {d N : ℕ}
    (H : Fin N → Mat d) (ρ σ : Mat d) : ℝ :=
  TothPitrik.separableSquared H ρ σ -
    (TothPitrik.separableSquared H ρ ρ + TothPitrik.separableSquared H σ σ) / 2

/-- Tóth–Pitrik, Conjecture 1, for mixed density matrices. -/
def wishpool_target_prop : Prop :=
  ∀ (d N : ℕ) (H : Fin N → Mat d), (∀ n, (H n).IsHermitian) →
    ∀ ρ σ : Mat d, IsDensity ρ → IsDensity σ → ρ * ρ ≠ ρ → σ * σ ≠ σ →
      TothPitrik.modifiedSeparableSquared H ρ σ ≤ TothPitrik.modifiedQuantumSquared H ρ σ
