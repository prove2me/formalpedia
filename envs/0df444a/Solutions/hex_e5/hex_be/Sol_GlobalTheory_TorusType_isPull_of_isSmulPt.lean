-- Prove2me | solution 1 for GlobalTheory.TorusType.isPull_of_isSmulPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:01:19.074658+00:00
-- url     : https://prove2.me/submissions/97440a67-ddea-4136-8e60-d7669e5a6387

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Theorems.hex_1c.hex_93.Thm_GlobalTheory_TorusType_val_tangent
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LieCombBaseChange_epsScale_over
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusType
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.TorusType
theorem _root_.solution [IsLocalRing R] (hG : GlobalFnsSt) {O : Type} [CommRing O] [StarRing O] [Module O D.X]
    (oa : D.OAct O) (a : O) (s : R) {φ : D.X → R} (hs : ∀ y, φ (star a • y) = s * φ y) {ν ν' : GtPt D (epsR R)}
    (ht : GtTanR ν) (hb : ν.b = 1)
    (hφ : ∀ (x : D.X) j, ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D (epsR R) ν.b x) j →
      TrivSqZeroExt.snd (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) =
        TrivSqZeroExt.fst (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) * φ x)
    (h : IsSmulPt oa a ν ν') : GtPt.IsPull (spMap (epsScaleR s)) ν ν' := by
  have := oa.onB.hom a
  obtain ⟨b, v⟩ := (isSmulPt_iff hG oa a ν ν').1 h
  refine (isPull_iff (Over.homMk (spMap (epsScaleR s)) (LieCombBaseChange.epsScale_over s)) ν ν').2
    ⟨by rw [b, hb, MonObj.one_comp, MonObj.comp_one], fun χ y J hJ => ?_⟩
  have C : IsCub (th D (T := epsR R) y J) := isCub_cubV D.cub hJ
  have e := (rosGen_add hG oa a hJ (1 : epsR R ⟶ D.P.A) 1 (cP D _ χ)).2
  rw [_root_.mul_one, MonObj.one_comp, C.s01, C.face, C.s01, C.face, _root_.mul_one, _root_.one_mul] at e
  have e₀ : val₂ (rosGen hG oa a) y J (cP D _ χ) ν.b = 1 := by rw [hb]; exact mul_eq_left.1 e.symm
  rw [v χ y J hJ, e₀, _root_.mul_one]
  have e₁ := val_tangent ht hb hφ (star a • χ) (RingHom.id _) y hJ
  rw [show spMap (RingHom.id (DualNumber R)) = 𝟙 _ from Spec.map_id _] at e₁
  refine Units.ext (e₁.trans (Eq.trans (congrArg _ ?_) (val_tangent ht hb hφ χ (epsScaleR s) y hJ).symm))
  rw [hs]
  ext <;> simp [epsScaleR, _root_.mul_comm]
end GlobalTheory.TorusType
