-- Prove2me | Theorems.hex_08.hex_f8.Thm_GlobalTheory_CxForm_integrable_dbar_integral_eq_zero
-- name    : GlobalTheory.CxForm.integrable_dbar_integral_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:19:00.194968+00:00
-- url     : https://prove2.me/theorems/08f8ae09-1ef7-5eff-bb3e-225ebff54e55
-- title:
--   Cx Form: integrable dbar integral eq zero
-- statement:
--   The Cx Form construction uses the integrable dbar integral eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralReTopDegreeDensityDbarEqZero.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralReTopDegreeDensityDbarEqZero.lean#L16-L29

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.integrable_dbar_integral_eq_zero {n : ℕ} {G : V n → ℂ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (u : V n) :
    Integrable (fun v => dbar G v u) ∧ ∫ v, dbar G v u = 0 := by sorry
