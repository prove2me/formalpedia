-- Prove2me | Theorems.hex_04.hex_14.Thm_MeasureTheory_nonneg_radial_slice_iff
-- name    : MeasureTheory.nonneg_radial_slice_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:33:04.766049+00:00
-- url     : https://prove2.me/theorems/04147ef1-c5cd-4bcf-ac80-318411a87e06
-- title:
--   Measure Theory: nonneg radial slice iff
-- statement:
--   Nonnegative points on the slice of total `t` are parametrized by the positive simplex
--   of radius `t` in the free coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L66-L79
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L66-L79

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

theorem MeasureTheory.nonneg_radial_slice_iff (i : ι) (t : ℝ) (v : {j : ι // j ≠ i} → ℝ) :
    (∀ j, 0 ≤ (Homeomorph.funSplitAt ℝ i).symm (t - ∑ k, v k, v) j) ↔
      v ∈ posSimplex {j : ι // j ≠ i} t := by sorry
