-- Prove2me | Theorems.hex_37.hex_ea.Thm_JHolomorphic_HasWeakPartialsOn_univ_of_contDiffOn_im_ne_zero
-- name    : JHolomorphic.HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T16:12:05.513888+00:00
-- url     : https://prove2.me/theorems/37ea3afc-64d7-5686-bdbb-00b952e75fb0
-- title:
--   Weak partial derivatives of a continuous function that is C^1 off the real axis
-- statement:
--   Let $E$ be a real Banach space and $u:\mathbb C\to E$ continuous with compact support and of class $C^1$ on $\{\operatorname{Im}z\ne0\}$. Suppose the classical partial derivatives $u_s=Du(\cdot)1$ and $u_t=Du(\cdot)i$ are integrable on $\mathbb C$. Then $u_s,u_t$ are weak partial derivatives of $u$ on all of $\mathbb C$: for every real $C^\infty$ test function $\varphi$ with compact support,
--   $$\int\partial_s\varphi\,u=-\int\varphi\,u_s,\qquad\int\partial_t\varphi\,u=-\int\varphi\,u_t.$$
--
--   Role: the real axis is removable for weak differentiability of continuous functions; this applies in particular to functions on the plane assembled from two half-plane pieces that match continuously on the axis.
--
--   **Formalization Note** The conclusion is `HasWeakPartialsOn Set.univ u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I)`. The values of `fderiv ℝ u` on the real axis are irrelevant (a null set). Integrability is `Integrable` for Lebesgue measure on `ℂ`.
-- source:
--   Standard Sobolev space theory (removable sets for weak derivatives); cf. D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- Weak partial derivatives across the real axis. Let `u : ℂ → E` be continuous with compact
support and of class `C¹` on `{Im z ≠ 0}`, and suppose its classical partial derivatives
`Du(z) 1` and `Du(z) i` are integrable on `ℂ`. Then they are weak partial derivatives of `u` on
all of `ℂ`. -/
theorem HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℂ → E} (hc : Continuous u)
    (hcs : HasCompactSupport u) (hu : ContDiffOn ℝ 1 u {z : ℂ | z.im ≠ 0})
    (hs : Integrable (fun z => fderiv ℝ u z 1)) (ht : Integrable (fun z => fderiv ℝ u z Complex.I)) :
    HasWeakPartialsOn Set.univ u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) := by
  sorry

end JHolomorphic
