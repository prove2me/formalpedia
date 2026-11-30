-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:01:23.632592+00:00
-- url     : https://prove2.me/submissions/b5e52d7e-d344-44ad-8793-b74fee62753e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_2b.hex_c0.Thm_Auto_aux_continuous_standardBumpFiniteDensity_succ
public import Theorems.hex_8b.hex_b8.Thm_Auto_aux_standardBump_contDiff_intervalConvolution_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ContDiff ℝ 3 (aux_standardBumpFiniteDensity 4) := by
  have hD2 : ContDiff ℝ 1 (aux_standardBumpFiniteDensity 2) := by
    change ContDiff ℝ 1 (aux_standardBumpFiniteDensity 1 ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity (aux_standardBumpRadius 1))
    apply aux_standardBump_contDiff_intervalConvolution_succ 0 _ _
      (aux_standardBumpRadius_pos 1)
    exact contDiff_zero.mpr (aux_continuous_standardBumpFiniteDensity_succ 0)
  have hD3 : ContDiff ℝ 2 (aux_standardBumpFiniteDensity 3) := by
    change ContDiff ℝ 2 (aux_standardBumpFiniteDensity 2 ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity (aux_standardBumpRadius 2))
    apply aux_standardBump_contDiff_intervalConvolution_succ 1 _ _
      (aux_standardBumpRadius_pos 2) hD2
  change ContDiff ℝ 3 (aux_standardBumpFiniteDensity 3 ⋆[
    ContinuousLinearMap.mul ℝ ℝ, volume]
    aux_standardBumpIntervalDensity (aux_standardBumpRadius 3))
  exact aux_standardBump_contDiff_intervalConvolution_succ 2 _ _
    (aux_standardBumpRadius_pos 3) hD3
end Auto
