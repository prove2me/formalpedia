-- Prove2me | Theorems.hex_32.hex_34.Thm_RealIntervals_Ico_Ioo_with_endpoint
-- name    : RealIntervals.Ico_Ioo_with_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:18.830104+00:00
-- url     : https://prove2.me/theorems/32341c76-cca8-44f9-9b47-84c725e9c8f5
-- title:
--   Real Intervals: Ico Ioo with endpoint
-- statement:
--   The Real Intervals construction uses the Ico Ioo with endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L103-L112
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L103-L112

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.Ico_Ioo_with_endpoint {a b : ℝ} (hab : a < b)
    : Ico a b = (Ioo a b) ∪ {a} := by sorry
