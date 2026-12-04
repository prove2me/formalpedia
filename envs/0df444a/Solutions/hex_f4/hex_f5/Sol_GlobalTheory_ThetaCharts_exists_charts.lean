-- Prove2me | solution 1 for GlobalTheory.ThetaCharts.exists_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:37:32.784633+00:00
-- url     : https://prove2.me/submissions/bba8066b-187f-4f6a-988a-cf71c46d4867

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Theorems.hex_cf.hex_ec.Thm_GlobalTheory_ThetaCharts_exists_full_over
import Theorems.hex_ff.hex_10.Thm_GlobalTheory_ThetaCharts_exists_affine_theta
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_ThetaCharts_isThetaPt_comp
import Theorems.hex_e3.hex_39.Thm_GlobalTheory_ThetaCharts_exists_tateIso_of_level
import Theorems.hex_c4.hex_fa.Thm_GlobalTheory_ThetaCharts_theta_of_chart
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8f.hex_76.Thm_GlobalTheory_LevCover_add_map_nsmul
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_LevCover_datum_free
import Theorems.hex_d3.hex_54.Thm_GlobalTheory_LevCover_exists_finite_mod
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_49.hex_f2.Thm_GlobalTheory_ObjPull_pushEquiv_symm_left
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f8.hex_7c.Thm_GlobalTheory_exists_clopen_weilIs_iff
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_exists_finiteEtale_latticeTorsionHom
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_3e.hex_95.Thm_P2M_GlobalTheory_LevCover_spMap_comp___b854f9bdcdc0
import Theorems.hex_5c.hex_6e.Thm_P2M_GlobalTheory_LevCover_spMap_inj__60b6352f6bfd
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaCharts
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
variable {l : Geo.Tor.Level H} {B : Type} [CommRing B] {b : Base l B} {s₀ : S ⟶ Sp B}
namespace GlobalTheory.ThetaCharts
theorem _root_.solution (hL : Laws) (hL2 : Laws2) (o₀ : Obj D l b s₀) {F L : Type} [Field F] [CharZero F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (s : S ⟶ Sp F) [QuasiCompact s] [LocallyOfFiniteType s] {m : ℕ} (hm : Odd m)
    {ξ : Lˣ} (hξ : IsPrimitiveRoot ξ (m ^ 2)) :
    ∃ (Ix : Type) (_ : Finite Ix) (A : Ix → Type) (_ : ∀ i, CommRing (A i)) (x : ∀ i, Sp (A i) ⟶ S) (gam : ∀ i, L →+* A i)
      (J : Type) (_ : Finite J) (q : D.La → J) (w : ∀ i, J → A i), Function.Surjective q ∧
      (∀ i, ((gam i).comp (algebraMap F L)).FiniteType) ∧ (∀ i, x i ≫ s = spMap ((gam i).comp (algebraMap F L))) ∧
      (∀ (K : Type) [Field K] (y : Sp K ⟶ S) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left) (β : L →+* K),
        IsFibre o₀.t y o φ → y ≫ s = spMap (β.comp (algebraMap F L)) → (o.I.ζ (m ^ 2) : K) = β ξ →
        ∃ (i : Ix) (f : A i →+* K), f.comp (gam i) = β ∧ o.Theta m fun a => f (w i (q a))) ∧
      ∀ (i : Ix) (K : Type) [Field K] (f : A i →+* K) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left),
        IsFibre o₀.t (spMap f ≫ x i) o φ → ∃ I', (I'.ζ (m ^ 2) : K) = f (gam i ξ) ∧
          Full.Theta { o with I := I' } m fun a => f (w i (q a)) := by
  letI := H.starRing
  have hN : 0 < m ^ 2 := pow_pos hm.pos 2
  obtain ⟨hfree, hfin⟩ := datum_free D
  have hunit : ∀ (T : Scheme.{0}) (g : T ⟶ Sp F) (n : ℕ), 0 < n → IsUnit (n : Γ(T, ⊤)) := fun T g n hn => by
    have := (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.2 hn.ne')).map (fnOn g)
    rwa [map_natCast] at this
  obtain ⟨Z, et, R⟩ := @GlobalTheory.exists_finiteEtale_latticeTorsionHom S o₀.t.G _ o₀.t.comm (m ^ 2) D.La _ _ _ (objPolAV o₀).isAb
    (hunit S s _ hN)
  obtain ⟨W, α, g, hW, hg, hadd, hpow, HW⟩ := exists_full_over (D := D) o₀.t s hN hξ.pow_eq_one R
    (fun T x y c hu hx hy hc => GlobalTheory.exists_clopen_weilIs_iff hL S (objPolAV o₀) _ T x y c hN hu hx hy hc)
  obtain ⟨κ, _, q₀, hq₀⟩ := exists_finite_mod D.La hN
  let q : D.La → Set.range q₀ := Set.rangeFactorization q₀
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let r := Function.surjInv hq
  have hr : ∀ a, α (r (q a)) = α a := fun a => by
    obtain ⟨c, hc⟩ := hq₀ a (r (q a)) (congrArg Subtype.val (Function.surjInv_eq hq (q a))).symm
    rw [hc, hadd, add_map_nsmul hadd, hpow, _root_.mul_one]
  choose A _ x x' e hx hp v hv using fun p : W.left => exists_affine_theta hL.globalFns hL2.secBaseChangeAny
    (objPolAV o₀) m hm (T := W) (hunit _ (W.hom ≫ s) m hm.pos) (fun j => α (r j)) (fun j => hpow _) p
  have hv' : ∀ p, IsThetaPt (objPolAV o₀) m (T := Over.mk (x' p))
      (fun a => (Over.homMk (x p) (e p) : Over.mk (x' p) ⟶ W) ≫ α a) (fun a => v p (q a)) := fun p => by
    have := isThetaPt_comp (hv p) q
    simpa only [hr] using this
  haveI : CompactSpace W.left := by
    have : QuasiCompact (W.hom ≫ s) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (W.hom ≫ s)
  obtain ⟨Ix, hJ₀⟩ := isCompact_univ.elim_finite_subcover (fun p : W.left => Set.range (x p))
    (fun p => (x p).isOpenEmbedding.isOpen_range) (fun p _ => Set.mem_iUnion.2 ⟨p, hp p⟩)
  choose gam hgam using fun p => exists_spMap (x p ≫ g)
  have hs : ∀ p, x' p ≫ s = spMap ((gam p).comp (algebraMap F L)) := fun p => by
    rw [← spMap_comp'', ← hgam, Category.assoc, hg, ← e, Category.assoc]
  have hwe : ∀ (K : Type) [Field K] (y : Sp K ⟶ S) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left)
      (h : IsFibre o₀.t y o φ) (n : ℤ) (z z' : baseOver (Sp K) ⟶ o.P.A) (c : Kˣ),
      WeilIs o.P.A o.P.L n z z' (unitOn c) ↔ WeilIs o₀.t.G o₀.t.PP.L n (ObjPull.pushEquiv h.1 _ z)
        (ObjPull.pushEquiv h.1 _ z') (unitOn c) := fun K _ y o φ h n z z' c =>
    weilIs_grpPullback_of_comm _ _ o₀.t.G o.P.A y φ o₀.t.PP.L o.P.L o₀.t.PP.isLB o.P.isLB h.1 h.2.1 _ n z z' _ _ _
      rfl rfl
  have hact : ∀ (K : Type) [Field K] (y : Sp K ⟶ S) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left)
      (h : IsFibre o₀.t y o φ) (c : 𝓞 E) (z : baseOver (Sp K) ⟶ o.P.A),
      ObjPull.pushEquiv h.1 _ (z ≫ o.oa.act c) = ObjPull.pushEquiv h.1 _ z ≫ o₀.t.act.act c :=
    fun K _ y o φ h c z => by
      apply Over.OverMorphism.ext
      show (z.left ≫ _) ≫ _ = (z.left ≫ _) ≫ _
      rw [Category.assoc, h.2.2, Category.assoc]
  refine ⟨Ix, inferInstance, fun i => A i, inferInstance, fun i => x' i, fun i => gam i, Set.range q₀, inferInstance, q,
    fun i j => (Scheme.ΓSpecIso (CommRingCat.of (A i))).hom.hom (v i j), hq, fun i => ?_, fun i => hs i,
    fun K _ y o φ β h hy hζ => ?_, fun i K _ f o φ h => ?_⟩
  · have : LocallyOfFiniteType (spMap ((gam i).comp (algebraMap F L))) := by
      rw [← hs, ← e]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  · have hζ' : o.I.ζ (m ^ 2) = Units.map β.toMonoidHom ξ := Units.ext hζ
    obtain ⟨w, hw, hw'⟩ := (HW K ((baseOver (Sp K)).hom ≫ y) β ((congrArg (· ≫ s) (Category.id_comp y)).trans hy)
      (fun a => ObjPull.pushEquiv h.1 _ (o.I.ev (m ^ 2) a)) (fun a c => by rw [o.I.add, map_mul])
      (fun a => by rw [← map_pow, (o.I.onto _ hN _).2 ⟨a, rfl⟩, map_one])).2
      ⟨fun c a => by rw [o.I.lin, hact K y o φ h], fun a c => by
        rw [← hζ']; exact (hwe K y o φ h _ _ _ _).1 (o.I.isom _ hN a c)⟩
    let pt : Sp K := (⊥ : PrimeSpectrum K)
    obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 (hJ₀ (Set.mem_univ (w.left pt)))
    haveI := hx i
    have hsub : Set.range w.left ⊆ Set.range (x i) := by
      rintro _ ⟨z, rfl⟩
      rwa [Subsingleton.elim (α := PrimeSpectrum K) z pt]
    obtain ⟨f, hf⟩ := exists_spMap (A := K) (IsOpenImmersion.lift (x i) w.left hsub)
    have hf' : spMap f ≫ x i = w.left := by rw [← hf, IsOpenImmersion.lift_fac]
    refine ⟨⟨i, hi⟩, f, spMap_inj' ?_, theta_of_chart hL2.secBaseChangeAny o₀ hm (hv' i) h f ?_ fun a => ?_⟩
    · rw [← spMap_comp'', ← hgam, ← Category.assoc, hf', hw]
    · rw [← e, ← Category.assoc, hf']
      exact (Over.w w).trans (Category.id_comp _)
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (α a).left) hf')).trans
        (congrArg CommaMorphism.left (hw' a))
  · let w : Over.mk ((baseOver (Sp K)).hom ≫ spMap f ≫ x' i) ⟶ W := Over.homMk (spMap f ≫ x i) (by
      rw [Category.assoc, e]; exact (Category.id_comp _).symm)
    have a1 : ∀ a c, w ≫ α (a + c) = w ≫ α a * w ≫ α c := fun a c => by rw [hadd, MonObj.comp_mul]
    have p1 : ∀ a, (w ≫ α a) ^ m ^ 2 = 1 := fun a => by rw [← MonObj.comp_pow, hpow, MonObj.comp_one]
    obtain ⟨h1, h2⟩ := (HW K _ (f.comp (gam i)) ((congrArg (· ≫ s) (Category.id_comp _)).trans (by
      rw [Category.assoc, hs, spMap_comp'', RingHom.comp_assoc])) (fun a => w ≫ α a) a1 p1).1
      ⟨w, ((Category.assoc _ _ _).trans (congrArg (spMap f ≫ ·) (hgam i))).trans (spMap_comp'' _ _), fun _ => rfl⟩
    let Φ := ObjPull.pushEquiv h.1 (baseOver (Sp K))
    obtain ⟨I', hI, hI'⟩ := exists_tateIso_of_level
      (fun y y' c c' => weilIs_unique_fieldPoint _ _ _ o.P.isLB K (𝟙 _) (m ^ 2 : ℕ) y y' c c') o.I hN
      (hξ.map_of_injective (f := Units.map (f.comp (gam i)).toMonoidHom) (Units.map_injective (f.comp (gam i)).injective))
      (fun a => Φ.symm (w ≫ α a)) (fun a c => by rw [a1, map_mul]) (fun a => by rw [← map_pow, p1, map_one])
      (fun c a => by
        rw [MulEquiv.symm_apply_eq, hact K _ o φ h, MulEquiv.apply_symm_apply]; exact h1 c a)
      (fun a c => (hwe K _ o φ h _ _ _ _).2 (by
        rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]; exact h2 a c)) l
    refine ⟨I', congrArg Units.val hI, theta_of_chart (o := { o with I := I' }) (φ := φ) hL2.secBaseChangeAny o₀ hm
      (hv' i) h f rfl fun a => ?_⟩
    change _ = (I'.ev (m ^ 2) a).left ≫ φ
    rw [hI', ObjPull.pushEquiv_symm_left]
    exact (Category.assoc _ _ _).symm
end GlobalTheory.ThetaCharts
