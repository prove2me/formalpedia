-- Prove2me | solution 1 for Auto.aux_phiJ_theta_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:11.455514+00:00
-- url     : https://prove2.me/submissions/2ebc5f14-843e-417c-967a-7f29eb6ec529

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_25.hex_a3.Thm_Auto_aux_phiJ_theta_eq_zero_small
public import Theorems.hex_33.hex_c5.Thm_Auto_aux_phiJ_theta_eq_zero_large

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    Function.support (aux_phiJ_theta phi0 phi1) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) := by
  intro xi hxi
  rw [Auto.aux_annulusOne]
  constructor
  · by_contra hnot
    push Not at hnot
    have hsmall : |xi| ≤ 1 / 64 := by
      norm_num at hnot ⊢
      exact hnot.le
    exact (Function.mem_support.mp hxi)
      (aux_phiJ_theta_eq_zero_small phi0 phi1 hpair xi hsmall)
  · by_contra hnot
    push Not at hnot
    have hlarge : 64 < |xi| := by
      norm_num at hnot ⊢
      exact hnot
    exact (Function.mem_support.mp hxi)
      (aux_phiJ_theta_eq_zero_large phi0 phi1 hpair xi hlarge)
end Auto
