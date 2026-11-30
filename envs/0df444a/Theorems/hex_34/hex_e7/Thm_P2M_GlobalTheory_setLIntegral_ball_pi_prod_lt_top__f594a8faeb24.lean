-- Prove2me | Theorems.hex_34.hex_e7.Thm_P2M_GlobalTheory_setLIntegral_ball_pi_prod_lt_top__f594a8faeb24
-- name    : P2M_GlobalTheory_setLIntegral_ball_pi_prod_lt_top__f594a8faeb24
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:55.89714+00:00
-- url     : https://prove2.me/theorems/34e7e2ac-4b64-5e67-ba5b-3cfa4f4898b9
-- title:
--   P2 M Global Theory set LIntegral ball pi prod lt top  f594a8faeb24: P2 M Global Theory set LIntegral ball pi prod lt top  f594a8faeb24
-- statement:
--   The P2 M Global Theory set LIntegral ball pi prod lt top  f594a8faeb24 construction uses the P2 M Global Theory set LIntegral ball pi prod lt top  f594a8faeb24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFinite.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFinite.lean#L31-L33

import Mathlib
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem P2M_GlobalTheory_setLIntegral_ball_pi_prod_lt_top__f594a8faeb24 : ∀ {e : ℕ} (r : ℝ) (f : Fin e → ℂ → ENNReal), (∀ k, Measurable (f k)) →
    (∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, f k u < ⊤) → ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) < ⊤ := by sorry

alias «GlobalTheory».«setLIntegral_ball_pi_prod_lt_top'» := P2M_GlobalTheory_setLIntegral_ball_pi_prod_lt_top__f594a8faeb24
