-- Prove2me | Theorems.hex_03.hex_0d.Thm_SphereOddDegree_degreePos_eq_degreeOfIso
-- name    : SphereOddDegree.degreePos_eq_degreeOfIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:29:52.211119+00:00
-- url     : https://prove2.me/theorems/030d3512-7d8e-57b7-ba10-890a535fadc7
-- title:
--   Sphere Odd Degree: degree Pos eq degree Of Iso
-- statement:
--   **Compatibility with the conditional API.** `degreePos` is the conditional
--   `degreeOfIso` at the orientation's chosen identification.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L35-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L35-L37

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_eq_degreeOfIso (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = degreeOfIso (o.iso n hn) f := by sorry
