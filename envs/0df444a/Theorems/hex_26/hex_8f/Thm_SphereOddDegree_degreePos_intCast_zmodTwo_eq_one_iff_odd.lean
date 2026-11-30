-- Prove2me | Theorems.hex_26.hex_8f.Thm_SphereOddDegree_degreePos_intCast_zmodTwo_eq_one_iff_odd
-- name    : SphereOddDegree.degreePos_intCast_zmodTwo_eq_one_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:29.570333+00:00
-- url     : https://prove2.me/theorems/268fa935-de53-4596-88c6-511a26cc9ee0
-- title:
--   Sphere Odd Degree: degree Pos int Cast zmod Two eq one iff odd
-- statement:
--   **Mod-2 comparison.** The reduction of the degree to `ZMod 2` is `1` iff the
--   degree is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L114-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L114-L117

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_intCast_zmodTwo_eq_one_iff_odd (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    ((degreePos o hn f : ZMod 2) = 1) ↔ Odd (degreePos o hn f) := by sorry
