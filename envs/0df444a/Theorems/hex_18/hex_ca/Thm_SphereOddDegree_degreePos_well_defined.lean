-- Prove2me | Theorems.hex_18.hex_ca.Thm_SphereOddDegree_degreePos_well_defined
-- name    : SphereOddDegree.degreePos_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:36.623077+00:00
-- url     : https://prove2.me/theorems/18caf13d-823e-5664-aa75-322b8a14dccb
-- title:
--   Sphere Odd Degree: degree Pos well defined
-- statement:
--   **Choice independence.** Any two positive orientations assign the same degree:
--   the integer is read off the intrinsic endomorphism ring, independent of the chosen
--   identification.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L59-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L59-L62

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_well_defined (o o' : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = degreePos o' hn f := by sorry
