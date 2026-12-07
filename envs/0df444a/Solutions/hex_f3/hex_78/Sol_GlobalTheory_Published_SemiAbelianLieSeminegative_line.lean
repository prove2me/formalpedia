-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianLieSeminegative.line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:13.523211+00:00
-- url     : https://prove2.me/submissions/c8d1ff28-1e4e-4228-8da4-81e2b86678d5

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Theorems.hex_de.hex_f8.Thm_GlobalTheory_LieSemineg_isIntegral_curve
import Theorems.hex_10.hex_0d.Thm_GlobalTheory_LieSemineg_mono_of_ne_zero
import Theorems.hex_1a.hex_d3.Thm_GlobalTheory_LieVB_exists_isVB_of_isSemiAbelian
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_53.hex_e3.Thm_GlobalTheory_VB_lbIso_det_toMod
import Theorems.hex_bf.hex_b4.Thm_GlobalTheory_interNum_congr_lbIso
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (toMod)
open GlobalTheory.Twist (resM resM_resM resM_self)
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianLieSeminegative
open GlobalTheory.LieSemineg
variable (h : SemiAbelianLieSeminegative) {k : Type} [Field k] [CharZero k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)]
  (hs : SmoothOfRelativeDimension 1 (strHom k C)) (hp : IsProjOver (strHom k C))
  (hc : GeometricallyConnected (strHom k C)) (G : Over C) [GrpObj G] [IsSemiAbelian G]
include h hs hp hc
namespace GlobalTheory.Published.SemiAbelianLieSeminegative
theorem _root_.solution {S : LB C} (hS : S.IsLB) (φ : toMod S ⟶ Lie G) (hφ : φ ≠ 0) :
    interNum k (structureModule C) ![S] ≤ 0 := by
  have := isIntegral_curve hs hc
  obtain ⟨g, -, hg⟩ := exists_isVB_of_isSemiAbelian G
  have e := h k C hs hp hc G _ 1 (isVB_toMod hS) φ (mono_of_ne_zero (isVB_toMod hS) hg φ hφ)
  refine (interNum_congr_lbIso k _ (isLB_vecOne hS) (isLB_vecOne (isVB_toMod hS).isLB_det) fun j => ?_).trans_le e
  fin_cases j
  exact lbIso_det_toMod hS
end GlobalTheory.Published.SemiAbelianLieSeminegative
