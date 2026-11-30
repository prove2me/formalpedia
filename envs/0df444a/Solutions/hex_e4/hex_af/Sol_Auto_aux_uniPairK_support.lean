-- Prove2me | solution 1 for Auto.aux_uniPairK_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:57:03.021286+00:00
-- url     : https://prove2.me/submissions/200587af-e459-4857-8e9b-8ab4a34cf388

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution :
    Function.support aux_uniPairK ⊆ Set.Icc (-(1 / 64 : ℝ)) (1 / 64) := by
  rw [aux_uniPairK, ContDiffBump.support_normed_eq]
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hx' : |x| < (1 / 64 : ℝ) := by simpa [aux_uniPairKappa] using hx
  exact abs_le.mp hx'.le
end Auto
