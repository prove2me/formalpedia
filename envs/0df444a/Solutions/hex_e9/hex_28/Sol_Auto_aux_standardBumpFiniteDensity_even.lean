-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:13.929171+00:00
-- url     : https://prove2.me/submissions/e936bb39-dffb-4543-9011-f095a8113893

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_88.hex_6c.Thm_Auto_aux_standardBumpBaseDensity_even
public import Theorems.hex_e0.hex_47.Thm_Auto_aux_standardBumpIntervalDensity_even

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    aux_standardBumpFiniteDensity n (-x) = aux_standardBumpFiniteDensity n x := by
  induction n generalizing x with
  | zero => simpa [aux_standardBumpFiniteDensity] using aux_standardBumpBaseDensity_even x
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      exact MeasureTheory.convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ)
        (Filter.Eventually.of_forall fun y => ih y)
        (Filter.Eventually.of_forall fun y =>
          aux_standardBumpIntervalDensity_even (aux_standardBumpRadius n) y)
end Auto
