-- Prove2me | Theorems.hex_47.hex_d7.Thm_IDPDilation_integral_polytope_without_idp
-- name    : IDPDilation.integral_polytope_without_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:28.791387+00:00
-- url     : https://prove2.me/theorems/47d74bca-f9cc-5995-b7c0-1cb73ecbdc2e
-- title:
--   An integral polytope without the IDP: $\mathrm{conv}\{0,e_1,e_2,(1,1,2)\}$
-- statement:
--   Not every integral polytope has the integer decomposition property. Let
--
--   $$P=\operatorname{conv}\{(0,0,0),\,(1,0,0),\,(0,1,0),\,(1,1,2)\}\subseteq\mathbb R^3 .$$
--
--   Then $P$ is an integral polytope, but $P$ does not have the IDP. The integer point $(1,1,1)$ lies in $2P$, since it equals $\tfrac12\big((0,0,0)+(1,0,0)+(0,1,0)+(1,1,2)\big)$, yet it is not the sum of two integer points of $P$.
--
--   This is the example behind the remark in Ligthart's paper that 'not all integral polyhedra have the IDP [14]'. The remark is why integrality of the dilated polyhedron $N\cdot\{x\ge0:Ax=b\}$ alone does not suffice and an additional dilation is needed (Lemma 8), and why stronger structural properties are needed for matrices of bounded dual treedepth. The tetrahedron is a standard example of a non-normal lattice simplex (cf. Cox–Little–Schenck, *Toric Varieties*, §2.2).
--
--   **Formalization Note** The polytope is the convex hull of the four cast integer points; `IntegralPolytope` and `HasIDP` are the platform predicates.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Section 4 (before Lemma 9): 'Unfortunately, stronger properties are needed as not all integral polyhedra have the IDP [14].' Reference [14]: D. Cox, J. Little, H. Schenck, Toric Varieties, Section 2.2 (normal polytopes; non-normal lattice simplices).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem integral_polytope_without_idp :
    IntegralPolytope (convexHull ℝ (castVec '' ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} :
      Set (Fin 3 → ℤ)))) ∧
    ¬ HasIDP (convexHull ℝ (castVec '' ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} :
      Set (Fin 3 → ℤ)))) := by
  sorry

end IDPDilation
