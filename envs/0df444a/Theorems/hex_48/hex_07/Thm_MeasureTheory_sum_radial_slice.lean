-- Prove2me | Theorems.hex_48.hex_07.Thm_MeasureTheory_sum_radial_slice
-- name    : MeasureTheory.sum_radial_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:31:45.563743+00:00
-- url     : https://prove2.me/theorems/48077332-0bcd-409b-9008-908873aa03ac
-- title:
--   Measure Theory: sum radial slice
-- statement:
--   The affine slice with total `t` has coordinate sum `t`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L55-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L55-L62

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem MeasureTheory.sum_radial_slice (i : ι) (t : ℝ) (v : {j : ι // j ≠ i} → ℝ) :
    ∑ j, (Homeomorph.funSplitAt ℝ i).symm (t - ∑ k, v k, v) j = t := by sorry
