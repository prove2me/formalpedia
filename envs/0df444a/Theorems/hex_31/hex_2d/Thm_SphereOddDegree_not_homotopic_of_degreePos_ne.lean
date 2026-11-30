-- Prove2me | Theorems.hex_31.hex_2d.Thm_SphereOddDegree_not_homotopic_of_degreePos_ne
-- name    : SphereOddDegree.not_homotopic_of_degreePos_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:54.365067+00:00
-- url     : https://prove2.me/theorems/312d9426-6d46-5b1d-ab22-bc62a8e00120
-- title:
--   Sphere Odd Degree: not homotopic of degree Pos ne
-- statement:
--   **Homotopy-class invariant.** Self-maps of different positive degree are not
--   homotopic.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L74-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L74-L78

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.not_homotopic_of_degreePos_ne (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) {f g : C(Sphere n, Sphere n)}
    (h : degreePos o hn f ≠ degreePos o hn g) :
    ¬ ContinuousMap.Homotopic f g := by sorry
