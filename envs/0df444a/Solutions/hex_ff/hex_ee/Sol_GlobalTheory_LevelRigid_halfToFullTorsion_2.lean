-- Prove2me | solution 2 for GlobalTheory.LevelRigid.halfToFullTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:53:12.304473+00:00
-- url     : https://prove2.me/submissions/1aaf608d-af5c-45e1-85e4-6b783faf4529

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_LevelRigid_exists_comparison
import Theorems.hex_46.hex_e2.Thm_GlobalTheory_LevelRigid_pairing_weilTheta
import Theorems.hex_3a.hex_b5.Thm_GlobalTheory_LevelRigid_pairing_weilInv
import Theorems.hex_38.hex_81.Thm_GlobalTheory_LevelRigid_pairing_nondeg
import Theorems.hex_b3.hex_cc.Thm_GlobalTheory_LevelRigid_pairing_act_add
import Theorems.hex_52.hex_48.Thm_GlobalTheory_LevelRigid_pairing_act_mul
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_LevelRigid_pairing_act_kill
import Theorems.hex_23.hex_0d.Thm_GlobalTheory_LevelRigid_pairing_tors
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace GlobalTheory.LevelRigid
theorem _root_.solution (hR : WeilAdjoint) (hW : Out.WeilSt) (hND : Out.WeilNondegSt) (hBC : Out.PolBaseChangeSt) :
    HalfToFullTorsion := by
  intro E _ _ _ H D l c k _ bF a P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂ F _ _ _ hfix x hx
  letI := H.starRing
  obtain ⟨θ, wθ, -, hθm, hθφ, hθact, -, hwθ, -, -⟩ :=
    exists_comparison E H D l c k bF a P oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂
  have := hθm

  have hMk : (l.M : k) ≠ 0 := by
    have h0 : l.M ≠ 0 := by have := l.three_le; omega
    rw [← map_natCast bF]
    exact (map_ne_zero bF).2 (Nat.cast_ne_zero.mpr h0)
  have hM0 : (l.M : F) ≠ 0 := by
    have hC : (PowerSeries.C (l.M : k)) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      simp only [PowerSeries.constantCoeff_C, map_zero] at this
      exact hMk this
    have hfr : algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (PowerSeries.C (l.M : k)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k)))).2 hC
    have e : (l.M : F) = algebraMap (FractionRing (PowerSeries k)) F
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (PowerSeries.C (l.M : k))) := by
      simp
    rw [e]
    exact (map_ne_zero _).2 hfr

  have inj : ∀ y y' : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      y.left ≫ φ₂ = y'.left ≫ φ₂ → y = y' := fun y y' h =>
    Over.OverMorphism.ext (d₂.1.1.hom_ext h (by rw [Over.w y, Over.w y']))
  have fixMb : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      (∀ m ∈ l.Mb, z ≫ oP.onB.act m = 1) → z ≫ θ.hom = z := fun z hz =>
    inj _ _ (by rw [Over.comp_left, Category.assoc, hθφ]; exact hfix z hz)

  have h1mem : (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [l.coprime]; exact Submodule.mem_top
  obtain ⟨m1, hm1, m2, hm2, hm12⟩ := Submodule.mem_sup.mp h1mem
  have kill : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      z ^ l.M = 1 → ∀ m ∈ l.Mb, ∀ m' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E), z ≫ oP.onB.act (m * m') = 1 := by
    intro z hz m hm m' hm'
    have hmm := Ideal.mul_mem_mul hm hm'
    rw [l.prod] at hmm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmm
    rw [← hr]
    exact pairing_act_kill oP.onB z l.M hz r
  have hs : star m1 ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem _ hm1
  have hxθ : (x ≫ θ.hom) ^ l.M = 1 := pairing_tors x θ.hom hθm l.M hx
  have hx2 : (x ≫ oP.onB.act m1) ^ l.M = 1 := pairing_tors x _ (oP.onB.hom m1) l.M hx
  have hx2θ : ((x ≫ oP.onB.act m1) ≫ θ.hom) ^ l.M = 1 := pairing_tors _ θ.hom hθm l.M hx2

  have hfix1 : (x ≫ oP.onB.act m2) ≫ θ.hom = x ≫ oP.onB.act m2 := fixMb _ fun m hm => by
    rw [← pairing_act_mul]; exact kill x hx m hm m2 hm2

  have hpair : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      z ^ l.M = 1 → Out.WeilIs P.toPre.P.A P.toPre.P.L l.M
        (((x ≫ oP.onB.act m1) ≫ θ.hom) * (x ≫ oP.onB.act m1)⁻¹) z 1 := by
    intro z hz
    have hwt : (z ≫ oP.onB.act (star m1)) ^ l.M = 1 := pairing_tors z _ (oP.onB.hom (star m1)) l.M hz
    have hwfix : (z ≫ oP.onB.act (star m1)) ≫ θ.hom = z ≫ oP.onB.act (star m1) := fixMb _ fun m hm => by
      rw [← pairing_act_mul]; exact kill z hz m hm (star m1) hs
    obtain ⟨cv, hcv, huniq⟩ := (hW _ P.toPre.P l.M _).1 x (z ≫ oP.onB.act (star m1)) hx hwt
    obtain ⟨cv', hcv', -⟩ := (hW _ P.toPre.P l.M _).1 (x ≫ θ.hom) (z ≫ oP.onB.act (star m1)) hxθ hwt
    have hcvx : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M x (z ≫ oP.onB.act (star m1)) cv' :=
      pairing_weilTheta hW inferInstance P.toPre.P θ hθm wθ hwθ l.M x _ hx hwt cv' (by rw [hwfix]; exact hcv')
    have hcc : cv' = cv := huniq cv' hcvx
    rw [hcc] at hcv'
    have h1 : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M ((x ≫ oP.onB.act m1) ≫ θ.hom) z cv := by
      rw [Category.assoc, hθact m1, ← Category.assoc]
      exact (hR _ P.toPre.P (𝓞 E) oP.onB l.M _ (x ≫ θ.hom) z m1 cv hxθ hz).2 hcv'
    have h2 : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M (x ≫ oP.onB.act m1) z cv :=
      (hR _ P.toPre.P (𝓞 E) oP.onB l.M _ x z m1 cv hx hz).2 hcv
    have h3 := pairing_weilInv hW P.toPre.P l.M _ z hx2 hz cv h2
    have h4 := (hW _ P.toPre.P l.M _).2.1 _ _ z cv cv⁻¹ h1 h3
    rwa [mul_inv_cancel] at h4
  have hu : ((x ≫ oP.onB.act m1) ≫ θ.hom) * (x ≫ oP.onB.act m1)⁻¹ = 1 :=
    pairing_nondeg hW hND hBC P.toPre.P F _ l.M hM0 _
      (by rw [mul_pow, inv_pow, hx2θ, hx2, inv_one, _root_.one_mul]) hpair
  have hfix2 : (x ≫ oP.onB.act m1) ≫ θ.hom = x ≫ oP.onB.act m1 := mul_inv_eq_one.mp hu
  have hsplit : (x ≫ oP.onB.act m1) * (x ≫ oP.onB.act m2) = x := by
    rw [← pairing_act_add, hm12, oP.onB.map_one, Category.comp_id]
  have hθx : x ≫ θ.hom = x := by
    calc x ≫ θ.hom = ((x ≫ oP.onB.act m1) * (x ≫ oP.onB.act m2)) ≫ θ.hom := by rw [hsplit]
      _ = ((x ≫ oP.onB.act m1) ≫ θ.hom) * ((x ≫ oP.onB.act m2) ≫ θ.hom) := MonObj.mul_comp _ _ _
      _ = x := by rw [hfix1, hfix2, hsplit]
  rw [← hθφ, ← Category.assoc, ← Over.comp_left, hθx]
end GlobalTheory.LevelRigid
