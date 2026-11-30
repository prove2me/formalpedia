-- Prove2me | Theorems.hex_0b.hex_3e.Thm_SphereOddDegree_SphereDegreeSetup_degreeTopCat_id
-- name    : SphereOddDegree.SphereDegreeSetup.degreeTopCat_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:21.958594+00:00
-- url     : https://prove2.me/theorems/0b3ee416-9818-542e-8fc1-b654289b99fd
-- title:
--   Sphere Degree Setup: degree Top Cat id
-- statement:
--   The `TopCat`-degree of the identity morphism is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L100-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L100-L102

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degreeTopCat_id {n : ℕ} (hn : 1 ≤ n) :
    S.degreeTopCat hn (𝟙 (TopCat.sphere.{0} n)) = 1 := by sorry
