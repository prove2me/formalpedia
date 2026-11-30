-- Prove2me | Theorems.hex_31.hex_fa.Thm_SphereOddDegree_SphereDegreeSetup_odd_degree_antipodal
-- name    : SphereOddDegree.SphereDegreeSetup.odd_degree_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:37:30.01677+00:00
-- url     : https://prove2.me/theorems/31fa6d8e-0a69-5019-826a-146343974fdf
-- title:
--   Sphere Degree Setup: odd degree antipodal
-- statement:
--   The degree of the antipodal map is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L149-L151
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L149-L151

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_b4.hex_53.Thm_SphereOddDegree_SphereOrientation_odd_degree_antipodal

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.odd_degree_antipodal {n : ℕ} (hn : 1 ≤ n) :
    Odd (S.degree hn (antipodal n)) := by sorry
