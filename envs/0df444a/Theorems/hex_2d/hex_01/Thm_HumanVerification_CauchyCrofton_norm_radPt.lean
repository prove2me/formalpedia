-- Prove2me | Theorems.hex_2d.hex_01.Thm_HumanVerification_CauchyCrofton_norm_radPt
-- name    : HumanVerification.CauchyCrofton.norm_radPt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:02.738051+00:00
-- url     : https://prove2.me/theorems/2d017307-f395-50ef-b7e3-bceec3553eee
-- title:
--   Cauchy Crofton: norm rad Pt
-- statement:
--   The Cauchy Crofton construction uses the norm rad Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L258-L261
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L258-L261

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.norm_radPt (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    ‖radPt K θ‖ = rad K θ := by sorry
