-- Prove2me | Theorems.hex_18.hex_33.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_one_or_neg_one
-- name    : SphereOddDegree.degreeOfIso_antipodal_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:21:37.771145+00:00
-- url     : https://prove2.me/theorems/1833ea78-6969-5b25-bf8a-46913f9ada92
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal eq one or neg one
-- statement:
--   **The degree of the antipodal map is `±1`.** Which sign occurs is `(-1)^(n+1)`
--   after choosing the standard orientation identification `Hₙ(Sⁿ;ℤ) ≅ ℤ`
--   (cf. `det_ambientNeg`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L158-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L158-L160

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_eq_one_or_neg_one {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) = 1 ∨ degreeOfIso e (antipodal n) = -1 := by sorry
