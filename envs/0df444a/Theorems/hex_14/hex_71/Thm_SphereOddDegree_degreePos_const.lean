-- Prove2me | Theorems.hex_14.hex_71.Thm_SphereOddDegree_degreePos_const
-- name    : SphereOddDegree.degreePos_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:33:43.546123+00:00
-- url     : https://prove2.me/theorems/147170ec-35c4-5bde-b525-8e8270872de2
-- title:
--   Sphere Odd Degree: degree Pos const
-- statement:
--   The degree of a one-point map is `0` (`n ≥ 1`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L83-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L83-L86

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_const (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (c : Sphere n) :
    degreePos o hn (ContinuousMap.const (Sphere n) c) = 0 := by sorry
