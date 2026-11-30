-- Prove2me | solution 1 for Auto.aux_phiJ_theta_deriv_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:31:38.951977+00:00
-- url     : https://prove2.me/submissions/10cf936b-e7e4-42b0-b879-d520ba135fa8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_27.hex_fb.Thm_Auto_aux_phiJ_profile_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (m : ℕ) (xi : ℝ) :
    iteratedDeriv m (aux_phiJ_theta phi0 phi1) xi =
      ((2 : ℝ) ^ (-5 : ℤ)) ^ m •
        iteratedDeriv m (aux_phiJ_profile phi0) ((2 : ℝ) ^ (-5 : ℤ) * xi) -
      ((2 : ℝ) ^ (5 : ℤ)) ^ m •
        iteratedDeriv m (aux_phiJ_profile phi1) ((2 : ℝ) ^ (5 : ℤ) * xi) := by
  have hF0 : ContDiff ℝ m (aux_phiJ_profile phi0) :=
    (aux_phiJ_profile_smooth phi0).of_le
      (show (m : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
        exact WithTop.coe_le_coe.mpr le_top)
  have hF1 : ContDiff ℝ m (aux_phiJ_profile phi1) :=
    (aux_phiJ_profile_smooth phi1).of_le
      (show (m : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
        exact WithTop.coe_le_coe.mpr le_top)
  have hcomp0 : ContDiff ℝ m
      (fun x : ℝ => aux_phiJ_profile phi0 ((2 : ℝ) ^ (-5 : ℤ) * x)) :=
    hF0.comp (contDiff_const.mul contDiff_id)
  have hcomp1 : ContDiff ℝ m
      (fun x : ℝ => aux_phiJ_profile phi1 ((2 : ℝ) ^ (5 : ℤ) * x)) :=
    hF1.comp (contDiff_const.mul contDiff_id)
  change iteratedDeriv m
    ((fun x : ℝ => aux_phiJ_profile phi0 ((2 : ℝ) ^ (-5 : ℤ) * x)) -
      (fun x : ℝ => aux_phiJ_profile phi1 ((2 : ℝ) ^ (5 : ℤ) * x))) xi = _
  rw [iteratedDeriv_sub hcomp0.contDiffAt hcomp1.contDiffAt,
    congrFun (iteratedDeriv_comp_const_smul hF0 ((2 : ℝ) ^ (-5 : ℤ))) xi,
    congrFun (iteratedDeriv_comp_const_smul hF1 ((2 : ℝ) ^ (5 : ℤ))) xi]
end Auto
