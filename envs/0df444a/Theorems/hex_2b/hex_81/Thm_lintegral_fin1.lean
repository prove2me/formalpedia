-- Prove2me | Theorems.hex_2b.hex_81.Thm_lintegral_fin1
-- name    : lintegral_fin1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:16.348553+00:00
-- url     : https://prove2.me/theorems/2b81e7f8-84ad-40e1-97e6-2c26d2c34771
-- title:
--   lintegral fin1: lintegral fin1
-- statement:
--   The lintegral fin1 construction uses the lintegral fin1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L504-L507
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L504-L507

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem lintegral_fin1 (F : (Fin 1 → ℝ) → ENNReal) :
    ∫⁻ v : (Fin 1 → ℝ), F v = ∫⁻ x : ℝ, F (fun _ ↦ x) := by sorry
