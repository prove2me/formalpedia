-- Prove2me | Theorems.hex_1d.hex_7b.Thm_ExoticMean_Periodization_periodize_shifted
-- name    : ExoticMean.Periodization.periodize_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:23.257037+00:00
-- url     : https://prove2.me/theorems/1d7b6c28-7ac2-50f7-89a5-b87843d21d3f
-- title:
--   Periodization: periodize shifted
-- statement:
--   The Periodization construction uses the periodize shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L238-L252
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L238-L252

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization

theorem ExoticMean.Periodization.periodize_shifted (a : ℝ) (f : TestFunction) :
    periodize (shifted a f) = translate a (periodize f) := by sorry
