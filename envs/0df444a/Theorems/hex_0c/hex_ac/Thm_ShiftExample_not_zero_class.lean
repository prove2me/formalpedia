-- Prove2me | Theorems.hex_0c.hex_ac.Thm_ShiftExample_not_zero_class
-- name    : ShiftExample.not_zero_class
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:00.555721+00:00
-- url     : https://prove2.me/theorems/0cac7001-1b77-479b-afb0-25d8c08f23d8
-- title:
--   Shift Example: not zero class
-- statement:
--   The system of Proposition 3.1 is not of the zero-class (Definition 1.4).
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L513-L525
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L513-L525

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

theorem ShiftExample.not_zero_class (hp : p ≠ ∞) : ¬ (shiftSystem hp).IsZeroClass := by sorry
