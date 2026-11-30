-- Prove2me | Theorems.hex_10.hex_bc.Thm_ALCS_eLpNorm_zeroExt
-- name    : ALCS.eLpNorm_zeroExt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:39.522137+00:00
-- url     : https://prove2.me/theorems/10bca138-11d1-585a-afd0-d7ac0f9ce1cd
-- title:
--   ALCS: e Lp Norm zero Ext
-- statement:
--   The ALCS construction uses the e Lp Norm zero Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L116-L118
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L116-L118

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}

theorem ALCS.eLpNorm_zeroExt (u : Lp U p muPlus) :
    eLpNorm (zeroExt ⇑u) p volume = eLpNorm (⇑u) p muPlus := by sorry
