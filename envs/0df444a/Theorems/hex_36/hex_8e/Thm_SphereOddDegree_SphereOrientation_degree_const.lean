-- Prove2me | Theorems.hex_36.hex_8e.Thm_SphereOddDegree_SphereOrientation_degree_const
-- name    : SphereOddDegree.SphereOrientation.degree_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:46:56.196483+00:00
-- url     : https://prove2.me/theorems/368e665e-f0f6-4501-944a-04816a846874
-- title:
--   Sphere Orientation: degree const
-- statement:
--   The degree of a one-point map is `0` (`n ≥ 1`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L171-L173
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L171-L173

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_const {n : ℕ} (hn : n ≠ 0) (c : Sphere n) :
    o.degree (ContinuousMap.const (Sphere n) c) = 0 := by sorry
