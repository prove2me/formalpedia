-- Prove2me | Theorems.hex_30.hex_d9.Thm_Real_inv_rpow_logb
-- name    : Real.inv_rpow_logb
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:36.535136+00:00
-- url     : https://prove2.me/theorems/30d9e848-9b7a-499f-b65f-216f84c9a2e2
-- title:
--   Real: inv rpow logb
-- statement:
--   The source theorem `Real.inv_rpow_logb` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Real.lean#L9-L12

import Mathlib.Analysis.SpecialFunctions.Log.Base



open Real

theorem Real.inv_rpow_logb {b : ℝ} (hb : 0 < b) (hb' : b ≠ 1) {x : ℝ} (hx : 0 < x) :
    b⁻¹ ^ Real.logb b x = x⁻¹ := by sorry
