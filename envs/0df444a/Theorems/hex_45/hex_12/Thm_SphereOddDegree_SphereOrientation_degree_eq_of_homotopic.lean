-- Prove2me | Theorems.hex_45.hex_12.Thm_SphereOddDegree_SphereOrientation_degree_eq_of_homotopic
-- name    : SphereOddDegree.SphereOrientation.degree_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:41.338055+00:00
-- url     : https://prove2.me/theorems/4512a5fe-c878-5c57-9a2d-f916b149188f
-- title:
--   Sphere Orientation: degree eq of homotopic
-- statement:
--   **Homotopy invariance of the degree** (conditional on the prism operator).
--   Homotopic self-maps of `Sphere n` have equal degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L132-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L132-L135

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_eq_of_homotopic (prism : SingularPrismOperator) {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    o.degree f = o.degree g := by sorry
