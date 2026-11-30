-- Prove2me | Theorems.hex_3a.hex_95.Thm_SphereOddDegree_SphereOrientationPos_degree_eq_of_homotopic
-- name    : SphereOddDegree.SphereOrientationPos.degree_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:58:39.422861+00:00
-- url     : https://prove2.me/theorems/3a9581c8-8050-5140-826d-0e5d0a141778
-- title:
--   Sphere Orientation Pos: degree eq of homotopic
-- statement:
--   **Homotopy invariance of the degree** (conditional on the prism operator).
--   Homotopic self-maps of `Sphere n` (`n ≥ 1`) have equal degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L102-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L102-L105

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_45.hex_12.Thm_SphereOddDegree_SphereOrientation_degree_eq_of_homotopic

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)

theorem SphereOddDegree.SphereOrientationPos.degree_eq_of_homotopic (prism : SingularPrismOperator) {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    o.degree hn f = o.degree hn g := by sorry
