-- Prove2me | Theorems.hex_04.hex_e2.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.SphereOrientation.degree_antipodal_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:57:56.362572+00:00
-- url     : https://prove2.me/theorems/04e20d26-8a69-5aeb-9d19-d9679263c615
-- title:
--   Sphere Orientation: degree antipodal int Cast zmod Two eq one
-- statement:
--   The mod-2 degree of the antipodal map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L196-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L196-L198

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_antipodal_intCast_zmodTwo_eq_one {n : ℕ} :
    ((o.degree (antipodal n) : ZMod 2)) = 1 := by sorry
