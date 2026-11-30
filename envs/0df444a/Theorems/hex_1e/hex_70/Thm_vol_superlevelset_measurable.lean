-- Prove2me | Theorems.hex_1e.hex_70.Thm_vol_superlevelset_measurable
-- name    : vol_superlevelset_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:06.118717+00:00
-- url     : https://prove2.me/theorems/1e707944-4296-5447-8135-fd5bbc56b0e5
-- title:
--   vol superlevelset measurable: vol superlevelset measurable
-- statement:
--   The vol superlevelset measurable construction uses the vol superlevelset measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L131-L140
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L131-L140

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem vol_superlevelset_measurable (f : ℝ → ENNReal)
    : Measurable (fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}) := by sorry
