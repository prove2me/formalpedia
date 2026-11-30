-- Prove2me | Theorems.hex_3a.hex_3e.Thm_ShiftExample_norm_op_le
-- name    : ShiftExample.norm_op_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:08.110218+00:00
-- url     : https://prove2.me/theorems/3a3e8072-e264-4867-9f41-b6959117e85c
-- title:
--   Shift Example: norm op le
-- statement:
--   The Shift Example construction uses the norm op le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L277-L282
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L277-L282

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}

theorem ShiftExample.norm_op_le (hφ : MeasurePreserving φ volume volume) (hA : MeasurableSet A) :
    ‖(op φ hφ A hA : Lp ℝ p muPlus →L[ℝ] Lp ℝ p muPlus)‖ ≤ 1 := by sorry
