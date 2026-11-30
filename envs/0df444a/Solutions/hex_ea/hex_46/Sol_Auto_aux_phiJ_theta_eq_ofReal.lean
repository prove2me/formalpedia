-- Prove2me | solution 1 for Auto.aux_phiJ_theta_eq_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:36:22.422155+00:00
-- url     : https://prove2.me/submissions/1e89965c-7e8c-4474-b588-165594065b0b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_c0.hex_45.Thm_Auto_aux_phiJ_theta_real_nonneg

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
    aux_phiJ_theta phi0 phi1 = fun xi => (aux_phiJ_thetaReal phi0 phi1 xi : ℂ) := by
  funext xi
  rcases aux_phiJ_theta_real_nonneg phi0 phi1 hpair xi with ⟨r, _, hr⟩
  change aux_phiJ_theta phi0 phi1 xi = ((aux_phiJ_theta phi0 phi1 xi).re : ℂ)
  rw [hr]
  norm_num
end Auto
