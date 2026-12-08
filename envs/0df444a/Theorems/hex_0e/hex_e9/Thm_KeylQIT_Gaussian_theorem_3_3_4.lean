-- Prove2me | Theorems.hex_0e.hex_e9.Thm_KeylQIT_Gaussian_theorem_3_3_4
-- name    : KeylQIT.Gaussian.theorem_3_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:21.582477+00:00
-- url     : https://prove2.me/theorems/0ee9b3ce-fcd0-5d30-adda-51059f7ffff3
-- title:
--   Theorem 3.3.4 — a Gaussian state with $1\times d$ degrees of freedom is separable iff it is ppt, iff $\alpha+i\tilde\sigma\ge0$
-- statement:
--   Let Alice have one mode ($\dim X_A=2$) and Bob $d$ modes ($\dim X_B=2d$), and let $\rho$ be a Gaussian state on $L^2(\mathbb R)\otimes L^2(\mathbb R^d)$ with any mean $m$ and correlation matrix $\alpha$, i.e. $\mathrm{tr}(W(x)\rho)=\exp(i\,m\cdot x-\tfrac14x\cdot\alpha\cdot x)$. Then
--   1. $\rho$ is separable (in the trace-norm closure of the convex hull of product states) if and only if $\rho$ is ppt (its partial transpose on Alice's factor is a positive operator); and
--   2. in other words, $\rho$ is separable if and only if the condition of Proposition 3.3.3 holds:
--   $$\alpha+i\tilde\sigma\ge0,\qquad\tilde\sigma=\begin{pmatrix}-\sigma_A&0\\0&\sigma_B\end{pmatrix}.$$
--   Both equivalences, in both directions, are stated, for every $d$.
--
--   Differences from the source:
--   - generalization: 1 × d degrees of freedom, d a number of modes (implicitly d ≥ 1) → every d : ℕ, including d = 0; reason: for d ≥ 1 the statement is the source's; at d = 0 it also holds (every state of L²(ℝ) ⊗ ℂ is a product state and ppt, and α + iσ̃ ≥ 0 follows from α + iσ ≥ 0 by complex conjugation)
--   - encoding: d canonical degrees of freedom, H = L²(ℝ^d), phase space ℝ^{2d} with R_{2j−1} = Q_j, R_{2j} = P_j; bipartite V = V_A ⊕ V_B, H = H_A ⊗ H_B → Alice's modes Fin 1, Bob's modes Fin d, L2 ι = L²(ℝ^ι), phase-space index ι × Fin 2 with (j,0) = Q_j, (j,1) = P_j, bipartite modes Fin 1 ⊕ Fin d with L²(ℝ^{Fin 1 ⊕ Fin d}) = L²(ℝ) ⊗ L²(ℝ^d); reason: Lean representation of the same objects
--   - encoding: density operator ρ ∈ S(H) → positive bounded operator with Σ_k ⟪b_k, ρ b_k⟫ = 1 in every orthonormal basis; reason: equivalent to positive, trace class, trace one
--   - reading: W(x) = exp(i x·σ·R) with [R_j, R_k] = −iσ_jk (3.57) → (W(x)g)(s) = exp(−iΣ_j(b_j s_j + a_j b_j/2)) g(s + a) for x = (a_j, b_j), i.e. exp(i(a·P − b·Q)) with [Q_j, P_k] = iδ_jk; reason: (3.57) with σ of (3.58) gives [Q_j, P_j] = −i, contradicting [Q_j, P_k] = iδ_jk on the same page; the chosen operators satisfy [Q_j, P_k] = iδ_jk and the Weyl relations (3.60) exactly as printed
--   - reading: "correlation matrix α" of a Gaussian state → the matrix α of (3.63) (real symmetric), tr(W(x)ρ) = Σ_k ⟪b_k, W(x)ρ b_k⟫ in every orthonormal basis; reason: (3.63) is the book's definition of a Gaussian state; with W(x) = exp(ix·σ·R) the second moments of (3.61) are σᵀασ instead of α, and the condition α + iσ̃ ≥ 0 is invariant under α ↦ σασᵀ (σᵀσ̃σ = σ̃), so the statement is the same for either matrix
--   - reading: separable = trace-norm convergent convex sum of product states (footnote 5, extending Definition 2.2.5) → trace-norm closure of the convex hull of product states (published Dependency50.P33.IsSeparable, applied to the matrix of ρ in a product orthonormal basis); reason: the definition used by the source's references [144, 170] for Gaussian states (a separable Gaussian state is in general a continuous mixture of product states); it contains every trace-norm convergent convex sum
--   - reading: ppt = (Id ⊗ Θ)ρ ≥ 0 (Definition 2.4.4, transpose on the second factor) → the partial transpose on Alice's factor with A^T = CA*C (p. 40), defined through its matrix elements on product vectors, is a positive operator; reason: Section 3.3 transposes Alice's factor (σ̃ = (−σ_A) ⊕ σ_B); the two partial transposes differ by the full transpose, which preserves positivity
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 3.3.4, p. 41

import Definitions.hex_65.hex_71.Def_KeylQIT_Gaussian_Basic

open Complex
open scoped Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-- **Theorem 3.3.4** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 3.3.4, p. 41). A Gaussian state `ρ` (any mean `m`, correlation
matrix `α`) of a quantum system with `1 × d` degrees of freedom — one mode for Alice
(`dim X_A = 2`) and `d` modes for Bob (`dim X_B = 2d`) — is separable if and only if it is ppt;
in other words, if and only if the condition `α + iσ̃ ≥ 0`, `σ̃ = (−σ_A) ⊕ σ_B`, of
Proposition 3.3.3 holds. -/
theorem theorem_3_3_4 (d : ℕ) (ρ : L2 (Fin 1 ⊕ Fin d) →L[ℂ] L2 (Fin 1 ⊕ Fin d))
    (m : (Fin 1 ⊕ Fin d) × Fin 2 → ℝ)
    (α : Matrix ((Fin 1 ⊕ Fin d) × Fin 2) ((Fin 1 ⊕ Fin d) × Fin 2) ℝ)
    (hρ : IsGaussianState ρ m α) :
    (IsSeparable ρ ↔ IsPPT ρ) ∧
      (IsSeparable ρ ↔ (complexify α + I • complexify (sigmaTilde (Fin 1) (Fin d))).PosSemidef) := by sorry

end KeylQIT.Gaussian
