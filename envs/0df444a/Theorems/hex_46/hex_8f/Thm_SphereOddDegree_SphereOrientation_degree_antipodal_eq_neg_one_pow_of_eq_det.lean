-- Prove2me | Theorems.hex_46.hex_8f.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_eq_neg_one_pow_of_eq_det
-- name    : SphereOddDegree.SphereOrientation.degree_antipodal_eq_neg_one_pow_of_eq_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:52:41.045829+00:00
-- url     : https://prove2.me/theorems/468fca95-0aec-5579-922c-4bfad616af4a
-- title:
--   Sphere Orientation: degree antipodal eq neg one pow of eq det
-- statement:
--   **Conditional full theorem, oriented form.** If the antipodal degree equals
--   its ambient determinant, it equals `(-1)^(n+1)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L114-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L114-L117

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_antipodal_eq_neg_one_pow_of_eq_det (n : ℕ)
    (h : DegreeEqAmbientDet (o.iso n)) :
    o.degree (antipodal n) = (-1) ^ (n + 1) := by sorry
