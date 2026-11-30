-- Prove2me | Theorems.hex_23.hex_84.Thm_SphereOddDegree_degreeOfIsoTop_pow
-- name    : SphereOddDegree.degreeOfIsoTop_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:19.51929+00:00
-- url     : https://prove2.me/theorems/23845a17-23ad-5fb6-b44a-30ef43f22a97
-- title:
--   Sphere Odd Degree: degree Of Iso Top pow
-- statement:
--   **Power law.** The `TopCat`-degree of a `k`-fold self-composite is the `k`-th
--   power of the degree: `degree (gᵏ) = (degree g)ᵏ` (powers in the endomorphism
--   monoid `End (TopCat.sphere n)`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L81-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L81-L84

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIsoTop_pow {n : ℕ} (e : SphereTopHomologyIso n)
    (g : End (TopCat.sphere.{0} n)) (k : ℕ) :
    degreeOfIsoTop e (g ^ k) = (degreeOfIsoTop e g) ^ k := by sorry
