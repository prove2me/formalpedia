-- Prove2me | solution 1 for Auto.aux_phiJ_theta_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:23.230573+00:00
-- url     : https://prove2.me/submissions/1a069b97-87e9-49f5-b736-2dcdb1d87a53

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
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_theta phi0 phi1) := by
  unfold aux_phiJ_theta
  exact ((aux_phiJ_profile_smooth phi0).comp (contDiff_const.mul contDiff_id)).sub
    ((aux_phiJ_profile_smooth phi1).comp (contDiff_const.mul contDiff_id))
end Auto
