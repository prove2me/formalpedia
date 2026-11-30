-- Prove2me | Theorems.hex_48.hex_77.Thm_ALCS_concat_shiftLeft
-- name    : ALCS.concat_shiftLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:57:13.531133+00:00
-- url     : https://prove2.me/theorems/4877c0c2-227c-58ec-990d-eeffffcb77b2
-- title:
--   ALCS: concat shift Left
-- statement:
--   For `a ≥ 0`, `u = u ⋄_a (shiftLeft a u)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L158-L169
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L158-L169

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

theorem ALCS.concat_shiftLeft (a : ℝ) (ha : 0 ≤ a) (u : Lp U p muPlus) :
    ⇑u =ᵐ[muPlus] concat a ⇑u ⇑(shiftLeft a u) := by sorry
