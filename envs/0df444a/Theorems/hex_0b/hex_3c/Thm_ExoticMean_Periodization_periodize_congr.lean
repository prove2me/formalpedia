-- Prove2me | Theorems.hex_0b.hex_3c.Thm_ExoticMean_Periodization_periodize_congr
-- name    : ExoticMean.Periodization.periodize_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:17.624592+00:00
-- url     : https://prove2.me/theorems/0b3c72c1-0c80-5268-a3dd-00b54c6968ad
-- title:
--   Periodization: periodize congr
-- statement:
--   The Periodization construction uses the periodize congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L139-L145
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L139-L145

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

theorem ExoticMean.Periodization.periodize_congr (f g : TestFunction) (heq : f.val =ᵐ[volume] g.val) :
    periodize f = periodize g := by sorry
