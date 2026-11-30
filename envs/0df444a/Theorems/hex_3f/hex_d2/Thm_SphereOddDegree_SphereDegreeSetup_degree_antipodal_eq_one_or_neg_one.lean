-- Prove2me | Theorems.hex_3f.hex_d2.Thm_SphereOddDegree_SphereDegreeSetup_degree_antipodal_eq_one_or_neg_one
-- name    : SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:31:45.60513+00:00
-- url     : https://prove2.me/theorems/3fd27017-597a-5492-9338-144885de17cc
-- title:
--   Sphere Degree Setup: degree antipodal eq one or neg one
-- statement:
--   The degree of the antipodal map is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L144-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L144-L146

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_6a.hex_a2.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_eq_one_or_neg_one

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_one_or_neg_one {n : ℕ} (hn : 1 ≤ n) :
    S.degree hn (antipodal n) = 1 ∨ S.degree hn (antipodal n) = -1 := by sorry
