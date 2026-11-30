-- Prove2me | Theorems.hex_2d.hex_35.Thm_SphereOddDegree_degreeOfIsoTop_comp
-- name    : SphereOddDegree.degreeOfIsoTop_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:34.633106+00:00
-- url     : https://prove2.me/theorems/2d35f6ee-799a-517f-85ec-e7b677609c1f
-- title:
--   Sphere Odd Degree: degree Of Iso Top comp
-- statement:
--   The Sphere Odd Degree construction uses the degree Of Iso Top comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L46-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L46-L51

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIsoTop_comp {n : ℕ} (e : SphereTopHomologyIso n)
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeOfIsoTop e (g ≫ h) = degreeOfIsoTop e h * degreeOfIsoTop e g := by sorry
