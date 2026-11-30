-- Prove2me | Theorems.hex_13.hex_82.Thm_SphereOddDegree_SphereOrientation_degreeTop_id
-- name    : SphereOddDegree.SphereOrientation.degreeTop_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:35.57752+00:00
-- url     : https://prove2.me/theorems/138257da-db60-568b-bdc9-460683042d0c
-- title:
--   Sphere Orientation: degree Top id
-- statement:
--   The oriented `TopCat`-degree of the identity is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L125-L126
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L125-L126

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degreeTop_id (n : ℕ) : o.degreeTop (𝟙 (TopCat.sphere.{0} n)) = 1 := by sorry
