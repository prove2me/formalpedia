-- Prove2me | Theorems.hex_0d.hex_8c.Thm_SphereOddDegree_SphereOrientation_odd_degree_homeomorph
-- name    : SphereOddDegree.SphereOrientation.odd_degree_homeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:46:32.905192+00:00
-- url     : https://prove2.me/theorems/0d8c7411-a4d4-5454-9982-6529513980d1
-- title:
--   Sphere Orientation: odd degree homeomorph
-- statement:
--   The degree of a self-homeomorphism is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L182-L184
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L182-L184

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.odd_degree_homeomorph {n : ℕ} (h : Sphere n ≃ₜ Sphere n) :
    Odd (o.degree (h : C(Sphere n, Sphere n))) := by sorry
