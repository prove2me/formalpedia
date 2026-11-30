-- Prove2me | Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
-- name    : ENNReal.le_one_div_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:02.317935+00:00
-- url     : https://prove2.me/theorems/3a70296c-9125-54ad-9750-0660283bdca2
-- title:
--   ENNReal: le one div iff
-- statement:
--   The source theorem `ENNReal.le_one_div_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L18-L20

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.le_one_div_iff {x y : ℝ≥0∞} : x ≤ 1 / y ↔ y ≤ 1 / x := by sorry
