# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tóth–Pitrik Conjecture 1 on modified De Palma–Trevisan Wasserstein distances

## Original statement

    For any positive integer \(d\), let \(H=(H_n)_{n=1}^N\) be a finite family of Hermitian matrices on \(\mathbb C^d\). For density matrices \(\rho,\sigma\), let \(\mathcal C_{\rm q}(\rho,\sigma)\) consist of the bipartite density matrices with first and second marginals \(\rho^{\mathsf T},\sigma\), respectively. Let \(\mathcal C_{\rm sep}(\rho,\sigma)\) consist of separable bipartite density matrices with first and second marginals \(\rho,\sigma\), respectively.
    
    Define
    \[
    \begin{aligned}
    D_{\rm DPT}(\rho,\sigma)^2
    &=\tfrac12\min_{\gamma\in\mathcal C_{\rm q}(\rho,\sigma)}
    \sum_{n=1}^N\operatorname{Tr}\!\bigl[(H_n^{\mathsf T}\otimes I-I\otimes H_n)^2\gamma\bigr],\\
    D_{\rm DPT,sep}(\rho,\sigma)^2
    &=\tfrac12\min_{\gamma\in\mathcal C_{\rm sep}(\rho,\sigma)}
    \sum_{n=1}^N\operatorname{Tr}\!\bigl[(H_n\otimes I-I\otimes H_n)^2\gamma\bigr].
    \end{aligned}
    \]
    For either subscript \(X\in\{\mathrm{DPT},\mathrm{DPT,sep}\}\), set
    \[
    \widetilde D_X(\rho,\sigma)^2
    =D_X(\rho,\sigma)^2-\tfrac12\bigl(D_X(\rho,\rho)^2+D_X(\sigma,\sigma)^2\bigr).
    \]
    For every such dimension and observable family and every pair of mixed density matrices, does
    \[
    \widetilde D_{\rm DPT,sep}(\rho,\sigma)^2
    \le \widetilde D_{\rm DPT}(\rho,\sigma)^2
    \]
    hold?

## Source or original work

    Géza Tóth and József Pitrik, Quantum Wasserstein distance and its relation to several types of fidelities, arXiv:2506.14523v6 (2026). §III.C.1, p. 10, Conjecture 1, Eq. (98). Definitions are on p. 2, Eq. (1), p. 3, Eqs. (12), (13), (18)–(19), and p. 9, Eq. (90).

## Definitions and assumptions

    A density matrix is positive semidefinite with trace one. Each of \(\rho\) and \(\sigma\) is mixed, meaning it has rank greater than one, or equivalently for a density matrix, its matrix square differs from itself. A separable state is a finite convex combination of tensor products of density matrices. The first marginal is the state on the first factor, obtained by tracing out the second factor. The second marginal is defined by tracing out the first factor. The transpose is the ordinary matrix transpose in the chosen orthonormal basis.
