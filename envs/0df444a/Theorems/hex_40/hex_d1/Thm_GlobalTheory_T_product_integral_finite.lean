-- Prove2me | Theorems.hex_40.hex_d1.Thm_GlobalTheory_T_product_integral_finite
-- name    : GlobalTheory.T.product_integral_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:50:08.635307+00:00
-- url     : https://prove2.me/theorems/40d12ed0-9574-578d-9821-60547edb7c5c
-- title:
--   T: product integral finite
-- statement:
--   The T construction uses the product integral finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFiniteStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFiniteStatement.lean#L6-L7

import Mathlib
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFinite
import Mathlib
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.product_integral_finite : ∀ {e : ℕ} (r : ℝ) (f : Fin e → ℂ → ENNReal), (∀ k, Measurable (f k)) → (∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, f k u < ⊤) → ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) < ⊤ := by sorry
