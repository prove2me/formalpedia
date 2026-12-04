-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.exists_smul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:12.781138+00:00
-- url     : https://prove2.me/submissions/8b8a0e39-0a7a-4fbd-bb25-671307ca9255

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_b2.hex_11.Thm_P2M_GlobalTheory_Ex_FamVal_toStk_valF__9cc2e7927c9e
import Theorems.hex_67.hex_76.Thm_GlobalTheory_Ex_FamVal_toStk_sF
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_Ex_FamVal_pt_fst
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Ex_FamVal_th_eq
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_Ex_FamVal_rg_eq
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_Ex_FamVal_famV_iff
import Theorems.hex_ce.hex_62.Thm_GlobalTheory_Ex_FamVal_sval_scale
import Theorems.hex_17.hex_a8.Thm_GlobalTheory_Ex_FamVal_isGenSec_base
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_43.hex_54.Thm_GlobalTheory_EmbPull_isGenSec_pullS
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_8e.Thm_GlobalTheory_ThetaCoord_isGenSec_pullS
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_VVRank_sv_pullS
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_fam
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_13.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_pt_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution (hS : SecBaseChangeAnySt) {s : Fam D F 1} {f : N.X → N.A → F} (h : ν.FamV s f) :
    ∃ c : F, ∀ x, f 0 x = c * N.th x := by
  let z : Sp F := IsLocalRing.closedPoint F
  have hJ := good ν z
  have H := (famV_iff ν z s f).1 h
  let b : TF (R := R) F ⟶ baseOver (Sp R) := Over.homMk (TF (R := R) F).hom (Category.comp_id _)
  have : IsAffine (TF (R := R) F).left := inferInstanceAs (IsAffine (Sp F))
  have : IsAffine (baseOver (Sp R)).left := inferInstanceAs (IsAffine (Sp R))
  have hg := EmbPull.isGenSec_pullS D.P hS b (isGenSec_base D.P ν.th ν.th_gen)
  obtain ⟨σ, hσ⟩ := exists_sec D.P.isLB (φ' := fun _ : Fin 1 => (snd (TF (R := R) F) D.P.A).left)
    (ε' := fun _ => (1 : ℤ)) (fun U _ g => by
      have p := prod_fam D F (𝟙 _) (ν.eX 0) 1 g
      have c₀ : cP D (DegPre.BF D F) (ν.eX 0) = 1 := by
        have := cPoint_nsmul D (DegPre.BF D F) 0 (ν.eX 0)
        rwa [zero_nsmul, pow_zero, ← map_zero ν.eX] at this
      simp only [Over.id_left, Category.id_comp] at p
      rw [p, c₀, _root_.one_mul, Nat.cast_one, sub_self, zpow_zero, _root_.one_mul, inv_mul_cancel_right,
        Fintype.prod_unique, zpow_one]) (s.s (ν.eX 0))
  obtain ⟨r, hr⟩ := hg σ
  refine ⟨valF (𝟙 (Sp F)) ⊤ r, fun x => ?_⟩
  have e := sval_scale (φ := fun _ : Fin 1 => (snd (TF (R := R) F) D.P.A).left) (ε := fun _ => (1 : ℤ))
    (c := (fst (TF (R := R) F) D.P.A).left.appTop.hom r) hr (pt ν x).left hJ
  have e₁ : gs (pt ν x).left z ⊤ ((fst (TF (R := R) F) D.P.A).left.appTop.hom r) = toStk z (valF (𝟙 (Sp F)) ⊤ r) := by
    refine (gs_pull _ _ z ⊤ trivial _).trans (Eq.trans ?_ (toStk_valF' (𝟙 (Sp F)) ⊤ z trivial r).symm)
    rw [← Over.comp_left, pt_fst]
    rfl
  have e₂ := (VVRank.sv_pullS D.P.A 1 b (VVRank.pullTo (φ' := fun _ : Fin 1 => (snd (baseOver (Sp R)) D.P.A).left)
      ν.th (snd (baseOver (Sp R)) D.P.A).left fun _ => Category.comp_id _) (pt ν x).left z hJ).trans
    (VVRank.sval_pullTo _ _ _ _ _ hJ)
  have e₃ : ((pt ν x).left ≫ (b ▷ D.P.A).left) ≫ (snd (baseOver (Sp R)) D.P.A).left = (ν.eA x).left := by
    rw [Category.assoc, VVRank.whisker_snd_left, ← Over.comp_left, lift_snd]
  have e₄ : toStk z (N.th x * ν.rg) = sval ν.th (ν.eA x).left z ν.J :=
    (congrArg (toStk z) (ν.th_eq x)).trans (toStk_sF hJ _ _)
  rw [e₃, ← e₄, map_mul, rg_eq] at e₂
  have e₅ := (H 0 x).trans ((hσ _ _ z _ hJ).symm.trans (e.trans (congrArg₂ (· * ·) e₁ e₂)))
  rw [pow_one, ← _root_.mul_assoc, ← map_mul] at e₅
  exact (toStk z).injective ((Units.mul_left_inj (rgU ν z)).1 e₅)
end GlobalTheory.Ex.FamVal
