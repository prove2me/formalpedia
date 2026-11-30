-- Prove2me | Theorems.hex_3b.hex_97.Thm_SphereOddDegree_SphereDegreeSetup_degree_antipodal_eq_neg_one_pow_of_eq_det
-- name    : SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_neg_one_pow_of_eq_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:57:14.194169+00:00
-- url     : https://prove2.me/theorems/3b97ea3f-2489-55fa-9def-520e93c9ad39
-- title:
--   Sphere Degree Setup: degree antipodal eq neg one pow of eq det
-- statement:
--   **Conditional antipodal value.** Given the orientation-sign datum
--   `DegreeEqAmbientDet` (degree of the antipodal map = its ambient determinant), the
--   antipodal degree is `(-1)^(n+1)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L156-L159
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L156-L159

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_46.hex_8f.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_eq_neg_one_pow_of_eq_det

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_neg_one_pow_of_eq_det {n : ℕ} (hn : 1 ≤ n)
    (h : DegreeEqAmbientDet (S.orientation.iso n hn)) :
    S.degree hn (antipodal n) = (-1) ^ (n + 1) := by sorry
