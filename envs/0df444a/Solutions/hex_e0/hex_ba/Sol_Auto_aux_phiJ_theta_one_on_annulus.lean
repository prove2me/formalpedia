-- Prove2me | solution 1 for Auto.aux_phiJ_theta_one_on_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:40.055011+00:00
-- url     : https://prove2.me/submissions/178af14e-5b69-4336-aeaf-f68922a2ebdb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_51.hex_4e.Thm_Auto_aux_phiJ_theta_eq_one_mid

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (xi : ℝ)
    (hxi : xi ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4)) :
    aux_phiJ_theta phi0 phi1 xi = 1 := by
  rw [Auto.aux_annulusOne] at hxi
  have hlow : 1 / 16 ≤ |xi| := by
    norm_num at hxi ⊢
    exact hxi.1
  have hhigh : |xi| ≤ 16 := by
    norm_num at hxi ⊢
    exact hxi.2
  exact aux_phiJ_theta_eq_one_mid phi0 phi1 hpair xi hlow hhigh
end Auto
