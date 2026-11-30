-- Prove2me | Theorems.hex_01.hex_87.Thm_SphereOddDegree_SphereOrientation_degreeTop_eq_of_homotopic
-- name    : SphereOddDegree.SphereOrientation.degreeTop_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:04.288437+00:00
-- url     : https://prove2.me/theorems/01870e03-06e4-5272-9d0f-25820c9fe1bd
-- title:
--   Sphere Orientation: degree Top eq of homotopic
-- statement:
--   **Oriented homotopy invariance of the `TopCat`-degree** (conditional on the
--   prism operator).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L142-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L142-L146

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degreeTop_eq_of_homotopic (prism : SingularPrismOperator) {n : ℕ}
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    o.degreeTop g = o.degreeTop h := by sorry
