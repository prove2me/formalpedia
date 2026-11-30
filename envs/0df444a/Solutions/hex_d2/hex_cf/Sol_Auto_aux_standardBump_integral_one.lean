-- Prove2me | solution 1 for Auto.aux_standardBump_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:41.148137+00:00
-- url     : https://prove2.me/submissions/d1ddc1cd-232a-42d8-90a7-917accc3df86

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_05.hex_12.Thm_Auto_aux_fourier_standardBump_eq_one_on


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    (∫ q : ℝ, standardBump q) = 1 := by
  have hfourier := aux_fourier_standardBump_eq_one_on 0 (by norm_num)
  rw [Real.fourier_real_eq_integral_exp_smul] at hfourier
  have hcomplex : (∫ q : ℝ, (standardBump q : ℂ)) = 1 := by
    simpa using hfourier
  exact_mod_cast hcomplex
end Auto
