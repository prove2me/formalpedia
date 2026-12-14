-- Prove2me | Theorems.hex_23.hex_5c.Thm_PurifMetrology_eq_F1
-- name    : PurifMetrology.eq_F1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:33.253159+00:00
-- url     : https://prove2.me/theorems/235c574b-16bf-51be-84cf-360cee20303c
-- title:
--   Eq. (F1) (continuity of the QCRB and HCRB) — $\theta\mapsto C_F(\rho_\theta,W)$ and $\theta\mapsto C_H(\rho_\theta,W)$ are continuous on $\Theta$
-- statement:
--   Under the regularity conditions (1)–(6) of Appendix A (Θ ⊆ ℝ^m open and bounded; ρ_θ density matrices of fixed rank r with a C³ eigen-decomposition with distinct positive eigenvalues; ρ injective on Θ; J(ρ_θ) ≻ 0 on Θ) and for every real cost matrix W ≻ 0, both θ ↦ C_F(ρ_θ, W) = Tr(W J(ρ_θ)⁻¹) and θ ↦ C_H(ρ_θ, W) are continuous on Θ: lim_{θ̌→θ} C_{H,F}(ρ_θ̌, W) = C_{H,F}(ρ_θ, W) for every θ ∈ Θ.
--
--   Differences from the source:
--   - encoding: lim_{θ̌→θ} C_{H,F}(ρθ̌, W) = C_{H,F}(ρθ, W) at θ ∈ Θ → ContinuousOn (fun θ => Cf ρ θ W) Θ ∧ ContinuousOn (fun θ => hcrb ρ θ W) Θ; reason: Θ is open, so continuity within Θ at θ is the two-sided limit; C_{H,F} is the paper's shorthand for both bounds
--   - reading: C_H(ρ, W) := min_X … (Eq. (5)) → hcrb := sInf of the objective values over the X satisfying Eq. (4); reason: attainment is not part of the statement; the value set is bounded below by 0 for W ⪰ 0 and nonempty under (6) (and, for ψ, by Appendix B), so the infimum is the paper's min whenever it is attained
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; no r ≤ d binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r appears only in this hypothesis, and for r > d it describes a full-rank family with distinct eigenvalues, the source's case of rank d
--   - encoding: QFIM J (SLD), Eq. (F2) for ρθ and (C19) for pure states → qfim: Eq. (F2) over Mathlib's eigenbasis of ρ x, sum over λ_k + λ_{k′} > 0, for every density-matrix family; the pure family is ϕ ↦ |ψ_ϕ⟩⟨ψ_ϕ|, where (F2) equals (C19); reason: (F2) is basis independent and is the paper's formula; one definition covers the mixed and the pure families
-- source:
--   arXiv:2605.03975v3, Eq. (F1), Appendix F, SM p. 8 (PDF 16)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_51.hex_10.Def_PurifMetrology_Cf

namespace PurifMetrology

open Matrix

/-- **Eq. (F1)** (arXiv:2605.03975v3, Appendix F, SM p. 8, PDF 16): continuity of the QCRB and
the HCRB, `lim_{θ̌→θ} C_{H,F}(ρ_θ̌, W) = C_{H,F}(ρ_θ, W)`, for every `θ ∈ Θ` (both `C_F` and
`C_H`), under the regularity conditions (1)–(6) and for every cost matrix `W ≻ 0`. -/
theorem eq_F1 {m d r : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA Θ ρ r lam e)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef) :
    ContinuousOn (fun θ => Cf ρ θ W) Θ ∧ ContinuousOn (fun θ => hcrb ρ θ W) Θ := by sorry

end PurifMetrology
