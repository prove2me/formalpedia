-- Prove2me | solution 1 for GlobalTheory.TorRef.polMapSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:06.959604+00:00
-- url     : https://prove2.me/submissions/b9f0ffa3-edb1-4263-af6c-fac1c134fdeb

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_a6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleMapExtendingModelMap
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_97.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunctionStatement
import Definitions.hex_78.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModelsStatement
import Definitions.hex_74.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferBaseChangeStatement
import Definitions.hex_3a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHolds
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_7d.hex_af.Thm_GlobalTheory_Models_exists_sabMap_extending
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_77.hex_1f.Thm_GlobalTheory_T_polarization_base_change_models
import Theorems.hex_ad.hex_70.Thm_GlobalTheory_T_polarization_transfer_base_change
import Theorems.hex_f1.hex_cb.Thm_GlobalTheory_T_polarization_transfer_with_function
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_90.hex_1c.Thm_GlobalTheory_homExtension_semiAbelian_dvr_unconditional
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : PolMapSt := by
  intro E _ _ _ H D l l' Xo Xo' c c' O O' _ _ β β' Z Z' BD BD' φ m b σ r ν hβ hβ' hO htw hσ hP hP' hr
  obtain ⟨π, hπ, hj⟩ := GlobalTheory.T.polarization_transfer_base_change E H D l l' Xo Xo' c c' O O' β β' Z Z' BD BD' φ m b σ r ν hβ hβ' hO htw hσ hP hP' hr
  obtain ⟨mu, hmu⟩ := exists_sabMap_extending GlobalTheory.homExtension_semiAbelian_dvr_unconditional E H _ _ O _
    (GlobalTheory.FiniteStable.twist σ hσ Z.oF.t) β _ _ O' _ Z'.oF.t β' (GlobalTheory.FiniteStable.twistCpt σ hσ (ofModel Z)) (ofModel Z') r
    ⟨ν.cm, ν.cart, ν.base, ν.act, ν.lin⟩ π hβ' hO Z'.oF.proper hj
  have hBD := GlobalTheory.T.polarization_transfer_with_function E H D l l' Xo Xo' c c' O O' β β' Z Z' BD BD' φ σ r ν hβ hβ' hO htw hσ hP.1 hP'.1 π hj
  let mu' : TwMap σ Z'.t Z.t π := ⟨mu.cm, mu.cart, mu.base, mu.act, mu.lin⟩
  exact ⟨π, hπ, mu', GlobalTheory.T.polarization_base_change_models E H D l l' Xo Xo' c c' O O' β β' Z Z' BD BD' m b σ π hπ mu' hP.2 hP'.2 hBD, hj, hmu,
    hBD⟩
end GlobalTheory.TorRef
