-- Prove2me | Theorems.hex_11.hex_43.Thm_SphereOddDegree_inducedOnTopHomology_const
-- name    : SphereOddDegree.inducedOnTopHomology_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:06.201057+00:00
-- url     : https://prove2.me/theorems/1143c819-0621-586b-99b3-095e5077aeef
-- title:
--   Sphere Odd Degree: induced On Top Homology const
-- statement:
--   **The induced top-homology endomorphism of a one-point map is `0`** (`n ≥ 1`).
--   The single-valued self-map factors through the one-point space `PUnit`, and the
--   induced map on `Hₙ` therefore factors through `Hₙ(PUnit) = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L91-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L91-L104

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnTopHomology_const {n : ℕ} (hn : n ≠ 0) (c : Sphere n) :
    inducedOnTopHomology (ContinuousMap.const (Sphere n) c) = 0 := by sorry
