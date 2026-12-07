-- Prove2me | Theorems.hex_29.hex_ed.Thm_ExactEmbezzlement_corollary_4_6
-- name    : ExactEmbezzlement.corollary_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:13.910903+00:00
-- url     : https://prove2.me/theorems/29eddf24-23c3-5bbe-913b-e8e25ca54635
-- title:
--   Corollary 4.6 — the semifinite summand is invisible to $Q$
-- statement:
--   Write $M=M_0\oplus M_1$ with $M_0$ of type III and $M_1$ semifinite, via a central projection $z$ ($M_0=zM$, $M_1=(1-z)M$). If $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$ and $Q=PP'$ (support projections of the marginals on $M$ and $M'$), then
--   $$QM_1Q=\{0\}.$$
--
--   Differences from the source:
--   - encoding: M = M_0 ⊕ M_1 with M_0 of type III and M_1 semifinite → a central projection z ∈ M with no nonzero finite projection below z and every nonzero projection below 1 − z majorizing a nonzero finite projection; conclusion Q(1 − z)XQ = 0 for X ∈ M; reason: the type-III/semifinite decomposition of a von Neumann algebra is given by a central projection
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 4.6, p. 25 (PDF page 25)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 4.6 (arXiv:2605.22713v2, p. 25): write `M = M_0 ⊕ M_1` by a central projection `z`
with `M_0 = zM` of type III and `M_1 = (1 − z)M` semifinite; for a monopartite protocol and
`Q = PP'`, `QM_1Q = {0}`. -/
theorem corollary_4_6 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (z : H →L[ℂ] H) (hzM : z ∈ M) (hz : IsProj z) (hzc : ∀ X ∈ M, z * X = X * z)
    (hM0 : ∀ q ∈ M, IsProj q → q * z = q → IsFiniteProjIn (M : Set (H →L[ℂ] H)) q → q = 0)
    (hM1 : ∀ p ∈ M, IsProj p → p * (1 - z) = p → p ≠ 0 →
      ∃ q ∈ M, IsProj q ∧ q ≠ 0 ∧ q * p = q ∧ IsFiniteProjIn (M : Set (H →L[ℂ] H)) q)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ) :
    ∀ X ∈ M, qProj M ψ * ((1 - z) * X) * qProj M ψ = 0 := by sorry

end ExactEmbezzlement
