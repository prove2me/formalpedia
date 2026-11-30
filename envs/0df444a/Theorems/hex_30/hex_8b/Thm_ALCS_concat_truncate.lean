-- Prove2me | Theorems.hex_30.hex_8b.Thm_ALCS_concat_truncate
-- name    : ALCS.concat_truncate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:12.970658+00:00
-- url     : https://prove2.me/theorems/308becd9-83dd-5593-a5c4-50ba71c3a94f
-- title:
--   ALCS: concat truncate
-- statement:
--   The ALCS construction uses the concat truncate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L206-L215
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L206-L215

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

theorem ALCS.concat_truncate (τ : ℝ) (u : Lp U p muPlus) :
    ⇑(truncate τ u) =ᵐ[muPlus] concat τ ⇑u ⇑(0 : Lp U p muPlus) := by sorry
