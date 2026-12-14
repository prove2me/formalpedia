-- Prove2me | Theorems.hex_3c.hex_46.Thm_PurifMetrology_appendix_B_positivity
-- name    : PurifMetrology.appendix_B_positivity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:41.119133+00:00
-- url     : https://prove2.me/theorems/3c46aad6-28c9-5aaa-b63b-6c32dae10f75
-- title:
--   Appendix B: positivity of J(ψθ,φ) — $J(\rho_\theta) \succ 0$ implies $J(\psi_{\theta,\varphi}) \succ 0$ for the purification of Theorem 1
-- statement:
--   Let Θ ⊆ ℝ^m be open and bounded and let ρ_θ (θ ∈ Θ) be a family of d×d density matrices of rank r with a C³ eigen-decomposition ρ_θ = Σ_{i≤r} λ_i,θ |e_i,θ⟩⟨e_i,θ| (λ_i,θ > 0 distinct, kernel vectors completing an orthonormal basis), i.e. Appendix A (1)–(4). Let Ω ⊆ ℝ^{r²−1} be open and bounded, {|f_j,φ⟩}_{j≤r} an orthonormal basis of ℂ^r for every φ ∈ Ω with ∂/∂φ_i |f_j,φ⟩ = −i H_i,φ |f_j,φ⟩, {H_i,φ}_{i=1}^{r²−1} a basis of the traceless Hermitian operators, and ψ_θ,φ the purification of Eq. (6). Then for every (θ, φ) ∈ Θ × Ω: if J(ρ_θ) ≻ 0, the (m + r² − 1)-parameter QFIM J(ψ_θ,φ) is positive definite.
--
--   Differences from the source:
--   - generalization: the setting of Theorem 1 (Appendix A (1)–(6), in particular (5) injectivity and (6) J(ρθ) ≻ 0 on all of Θ) → only (1)–(4) on Θ; J(ρθ) ≻ 0 assumed at the point θ; reason: the page proves "whenever J(ρθ) ≻ 0, J(ψθ,φ) ≻ 0" pointwise; under (5)–(6) the hypothesis holds at every θ, so this specializes to the source
--   - reading: last line: "the positivity of J(ρϕ)" → conclusion (qfim (purFamily …) (joinParam θ φ)).PosDef; reason: typo for J(ψϕ): the section title and its first sentence state J(ψθ,φ) ≻ 0
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
--   - encoding: ∂/∂φi |fj,φ⟩ = −iHi,φ |fj,φ⟩ for φ ∈ Ω → IsEnvBasis.deriv_eq: at every φ ∈ Ω each entry of f j has the partial derivative (HasLineDerivAt in the coordinate direction e_i) −I • (H i φ *ᵥ f j φ); all partial derivatives ∂_i (in qfim, hcrb) are lineDeriv along e_i; reason: this is the page's hypothesis that the partial derivatives exist with these values; no differentiability in other directions is assumed
--   - encoding: QFIM J (SLD), Eq. (F2) for ρθ and (C19) for pure states → qfim: Eq. (F2) over Mathlib's eigenbasis of ρ x, sum over λ_k + λ_{k′} > 0, for every density-matrix family; the pure family is ϕ ↦ |ψ_ϕ⟩⟨ψ_ϕ|, where (F2) equals (C19); reason: (F2) is basis independent and is the paper's formula; one definition covers the mixed and the pure families
--   - encoding: J(ψθ,φ), W* ∈ ℝ^{(m+r²−1)×(m+r²−1)}, first m indices θ, the rest φ; (·)_SS the θ–θ block → parameter index type Fin m ⊕ Fin (r²−1) (inl = θ, inr = φ) in EuclideanSpace ℝ (Fin m ⊕ Fin (r²−1)); (·)_SS = submatrix Sum.inl Sum.inl; W* = fromBlocks W 0 0 0; reason: the same ordering written as a sum type; the Euclidean norm of ℝ^{m+r²−1} is unchanged
-- source:
--   arXiv:2605.03975v3, Appendix B, SM p. 1 (PDF 9)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_b5.hex_4a.Def_PurifMetrology_purification

namespace PurifMetrology

open Matrix

/-- **Appendix B** (arXiv:2605.03975v3, SM p. 1, PDF 9): in the setting of Theorem 1, whenever
`J(ρ_θ) ≻ 0`, the `(m + r² − 1)`-parameter QFIM `J(ψ_{θ,φ})` of the purification is positive
definite.  Conditions (1)–(4) of Appendix A are assumed on `Θ`; `J(ρ_θ) ≻ 0` is assumed at the
point `θ` only. -/
theorem appendix_B_positivity {m d r : ℕ} (hrd : r ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hS : SpectralOn Θ ρ r lam e)
    (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (hE : IsEnvBasis Ω f H) :
    ∀ θ ∈ Θ, ∀ φ ∈ Ω, (qfim ρ θ).PosDef →
      (qfim (purFamily hrd lam e f) (joinParam θ φ)).PosDef := by sorry

end PurifMetrology
