-- Prove2me | solution 1 for GlobalTheory.ValuesIdent.exists_isPullDeg_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:58:59.048725+00:00
-- url     : https://prove2.me/submissions/c9d2dcd2-c8f8-4bbf-96a4-24dc0a8e16a2

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_78.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnesses
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvr
import Theorems.hex_78.hex_08.Thm_GlobalTheory_ValuesIdent_exists_psiOn_dvr
import Theorems.hex_ba.hex_8c.Thm_GlobalTheory_ValuesIdent_chart_of_om
import Theorems.hex_88.hex_39.Thm_GlobalTheory_ValuesIdent_good
import Theorems.hex_f8.hex_1e.Thm_GlobalTheory_ValuesIdent_toStk_vF
import Theorems.hex_53.hex_2e.Thm_GlobalTheory_ValuesIdent_exists_const
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_2e.hex_c4.Thm_GlobalTheory_CartTriple_exists_rigidified
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_aa.hex_74.Thm_GlobalTheory_WitnessData_exists_generic_lift
import Theorems.hex_86.hex_c4.Thm_GlobalTheory_WitnessData_exists_psi_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_17.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_vpt_ext
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5a.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRel_iff
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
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
open GlobalTheory GlobalTheory.ValuesIdent
open GlobalTheory.ArcPull (om pmaps_om mul_push)
namespace GlobalTheory.ValuesIdent
theorem _root_.solution : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D D' : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F] (N N' : NumD F) (ν : NumOf D F N) (ν' : NumOf D' F N') (J : NumD.Iso N N') (Ψ : D.P.A ≅ D'.P.A), IsMonHom Ψ.hom → LBIso D.P.L (D'.P.L.pull Ψ.hom.left) → ∀ (φ : TF (R := V) F ⊗ D.P.A ≅ TF (R := V) F ⊗ D'.P.A) (w : AbPartIso.BunIso φ), φ.hom ≫ fst _ _ = fst _ _ → φ.hom ≫ snd _ _ = snd _ _ ≫ Ψ.hom → w.IsGen → (∀ x, AbPartIso.Carries ν ν' φ x (J.φ x)) → (∀ x, (J.h x : F) * AbPartIso.wVal ν ν' w J.φ 1 = AbPartIso.wVal ν ν' w J.φ x) → ∃ e : IsPullDeg (RingHom.id V) D D', ∀ (k : ℕ) (p : QkPt D F k) (p' : QkPt D' F k) (q : N.QT k) (q' : N'.QT k), ν.QPt p q → ν'.QPt p' q' → q'.1.1.toAdd = J.e q.1.1.toAdd → J.Rel q.1.2 q'.1.2 → GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.Carries e p p' := by
  intro hL V _ _ _ D D' F _ _ N N' ν ν' I Ψ hΨ hiso φ w _ hsnd hw hcar hh
  have hs := specOf_id V
  have : IsMonHom Ψ.symm.hom := inferInstanceAs (IsMonHom Ψ.inv)
  have gp₀ : IsGrpPullback D'.P.A D.P.A (specOf (RingHom.id V)) Ψ.inv.left :=
    (isGrpPullback_of_iso Ψ.symm).congr hs.symm rfl
  obtain ⟨e, e_hom, he⟩ := grpPullback_iso gp₀ (isGrpPullback_pullback D.P.A (specOf (RingHom.id V)))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id V)) := ⟨_, rfl⟩
  replace he : Φ = Ψ.inv.left := hΦ.trans he
  have gp : IsGrpPullback D'.P.A D.P.A (specOf (RingHom.id V)) Φ := gp₀.congr rfl he.symm
  have i₁ : Ψ.hom.left ≫ Φ = 𝟙 _ := by rw [he, ← Over.comp_left, Ψ.hom_inv_id, Over.id_left]
  have i₂ : Φ ≫ Ψ.hom.left = 𝟙 _ := by rw [he, ← Over.comp_left, Ψ.inv_hom_id, Over.id_left]
  have hE : eSec D'.P.A ≫ Φ = specOf (RingHom.id V) ≫ eSec D.P.A := (cubeMapOf gp).e_comm
  obtain ⟨wD, gD, rD⟩ := CartTriple.exists_rigidified hE ⟨D.P.L, D.rig, D.P.isLB, D.rig_gen⟩
    ⟨D'.P.L, D'.rig, D'.P.isLB, D'.rig_gen⟩
    (hiso.symm.chartPull (chartPullSec D'.P.L Ψ.hom.left Φ i₂) (Geo.Tor.chartPullPull D.P.L Φ Φ rfl))
  have hq : (φ.hom ≫ snd _ _).left ≫ Φ = (snd (TF (R := V) F) D.P.A).left := by
    rw [hsnd, Over.comp_left, Category.assoc, i₁, Category.comp_id]
  have pt : ∀ x, (ν'.eA (I.φ x)).left ≫ Φ = (ν.eA x).left := fun x => by
    have a : ν'.eA (I.φ x) = ν.eA x ≫ Ψ.hom := by
      have b := congrArg (· ≫ snd _ _) (hcar x)
      simp only [Category.assoc, hsnd, lift_snd, lift_snd_assoc] at b
      exact b.symm
    rw [a, Over.comp_left, Category.assoc, i₁, Category.comp_id]
  let xe : D'.X ≃+ D.X := (ν'.eX.symm.trans I.e.symm).trans ν.eX
  have hxe : ∀ y, xe (ν'.eX (I.e y)) = ν.eX y := fun y => by simp [xe]
  have sur : ∀ x : D'.X, ∃ y, ν'.eX (I.e y) = x := (I.e.trans ν'.eX).surjective
  have cF : ∀ y, ν'.eA (I.φ (N.c y)) = DegPre.cF D' F (ν'.eX (I.e y)) := fun y => by rw [← I.c_eq, ν'.c_eq]
  have hc : ∀ y, (D'.c (ν'.eX (I.e y))).left ≫ Φ = (D.c (ν.eX y)).left := fun y => by
    refine DVR.GC.vpt_ext F D.P ?_ (Over.w _) ?_
    · rw [Category.assoc, gp.1.w, hs, Category.comp_id]; exact Over.w _
    · have a := pt (N.c y)
      rw [cF, ν.c_eq] at a
      exact (Category.assoc _ _ _).symm.trans a

  let Ω : (z : Sp F) → (TF (R := V) F ⟶ D'.P.A) → ((Sp F).presheaf.stalk z)ˣ := fun z x => om wD z ν.J ν'.J x.left
  let tu : (z : Sp F) → Fˣ →* ((Sp F).presheaf.stalk z)ˣ := fun z => Units.map (toStk z).toMonoidHom
  have hΩ : ∀ z x, tu z (I.h x) * Ω z (ν'.eA (I.φ x)) = Ω z 1 := fun z x => by
    obtain ⟨κ, hκ⟩ := exists_const hL.globalFns gD ν ν' w hw hq I.φ hcar z
    have a := (hκ x).trans (hκ 1).symm
    rw [← hh x, map_mul, map_one, map_one] at a
    have r₁ : (lift (𝟙 (TF (R := V) F)) (ν.eA 1)).left ≫ (snd (TF (R := V) F) D.P.A).left = (ν.eA 1).left :=
      congrArg Over.Hom.left (lift_snd _ _)
    have r₃ : (lift (𝟙 (TF (R := V) F)) (ν.eA 1)).left ≫ (φ.hom ≫ snd _ _).left = (ν'.eA (I.φ 1)).left :=
      congrArg Over.Hom.left ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) (hcar 1)).trans (lift_snd _ _)))
    have u : IsUnit (toStk z (AbPartIso.wVal ν ν' w I.φ 1)) :=
      ⟨_, (toStk_valF _ ((D'.P.L.pull _).U (fun _ => ν'.J (ν'.eA (I.φ 1)).left) ⊓
        (D.P.L.pull _).U (fun _ => ν.J (ν.eA 1).left)) z ⟨mem_pull.2 ((congrArg (fun q => q z ∈ D'.P.L.U (ν'.J (ν'.eA (I.φ 1)).left)) r₃).mpr
        (good ν' z _)), mem_pull.2 ((congrArg (fun q => q z ∈ D.P.L.U (ν.J (ν.eA 1).left)) r₁).mpr (good ν z _))⟩ _).symm⟩
    rw [← _root_.mul_assoc] at a
    exact Units.ext ((mul_comm _ _).trans (u.mul_right_cancel a))
  have rig : ∀ z : Sp F, val (Z := Sp F) (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (TF (R := V) F).hom z ν.J =
      Ω z 1 * val (Z := Sp F) (L := D'.P.L) (φ := fun _ : PUnit => eSec D'.P.A) (ε := fun _ => 1) D'.rig (TF (R := V) F).hom z ν'.J :=
    fun z => by
      have a := pmaps_om (Z := Sp F) (fun _ => hE) rD (TF (R := V) F).hom z (good ν z) (good ν' z)
      rw [Fintype.prod_unique, zpow_one, hs] at a
      exact (congrArg (fun q => val (Z := Sp F) (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig q z ν.J)
        (Category.comp_id _).symm).trans a
  obtain ⟨Wo, hWo, ⟨ψW⟩⟩ := exists_psiOn_dvr D
  obtain ⟨g, hg⟩ := WitnessData.exists_generic_lift hWo
  subst hΦ
  refine ⟨⟨e, e_hom, wD, (isGen_iff wD).2 gD, hE, ?_, xe, fun x => ?_, Wo, ψW, g,
    by rw [hg, hs, Category.comp_id], fun x => ?_⟩, fun k p p' q q' hp hp' hy hr => ⟨?_, fun x => ?_⟩⟩
  · exact (maps_iff wD (fun _ => eSec D'.P.A) (fun _ => eSec D.P.A) _ D'.rig D.rig (specOf (RingHom.id V)) _
      (rigPull_le (G' := D'.P.A) (G := D.P.A) _ (specOf (RingHom.id V)) hE D.P.L) (fun _ => rfl)).2 rD
  · obtain ⟨y, rfl⟩ := sur x
    rw [hxe]
    exact (hc y).trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hs.symm))
  · obtain ⟨y, rfl⟩ := sur x
    rw [hxe]
    have hx : D'.xK (ν'.eX (I.e y)) ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id V)) = D.xK (ν.eX y) :=
      (Category.assoc _ _ _).trans (congrArg (jK V ≫ ·) (hc y))
    refine WitnessData.exists_psi_pull wD ψW hg hx F fun z p q hp hq => ?_
    have v := chart_of_om gD (K := PUnit) (ε := fun _ => -1) (fun _ => hx) (D'.psi_gen _) (D.psi_gen _) (jFK (R := V) F) z
      (good ν z) (good ν' z) ?_ (fun _ => p) (fun _ => q) (fun _ => hp) (fun _ => hq)
    · rwa [Fintype.prod_unique] at v
    have a : tu z (N.ψ y) = _ * _ := Units.ext ((congrArg (toStk z) (ν.ψ_eq y)).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (toStk_vF _ _ (good ν z)) (toStk_vF _ _ (good ν z)))))
    have a' : tu z (N'.ψ (I.e y)) = _ * _ := Units.ext ((congrArg (toStk z) (ν'.ψ_eq (I.e y))).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (toStk_vF _ _ (good ν' z)) (toStk_vF _ _ (good ν' z)))))
    have b := congrArg (tu z) (I.ψ_eq y)
    have c := hΩ z (N.c y)
    rw [map_mul, a, a', rig z] at b
    rw [cF] at c
    have d : om wD z ν.J ν'.J (jFK (R := V) F ≫ D'.xK (ν'.eX (I.e y))) = Ω z (DegPre.cF D' F (ν'.eX (I.e y))) :=
      congrArg (om wD z ν.J ν'.J) (Category.assoc _ _ _).symm
    rw [Fintype.prod_unique, d, zpow_neg, zpow_one]
    have E := fun {s t : ((Sp F).presheaf.stalk z)ˣ} (h : s = t) => congrArg Additive.ofMul h
    have b₁ := E b
    have c₁ := E c
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at b₁ c₁ ⊢
    linear_combination (norm := abel) c₁ - b₁
  · show xe p'.y = p.y
    rw [← hp'.1, hy, hxe, hp.1]
  · obtain ⟨y, rfl⟩ := sur x
    show GenRel (F := F) wD (p'.g.s _) (p.g.s (xe _)) 1
    rw [hxe]
    let z : Sp F := (default : PrimeSpectrum F)
    have hb : p'.g.b = ν'.eA (I.φ q.1.2.b) := hp'.2.1.symm.trans (congrArg ν'.eA hr.1)
    have f₁ := pt (N.c y * q.1.2.b)
    have f₂ := pt (N.c y)
    have f₃ := pt q.1.2.b
    have f₄ := pt 1
    have c₁ := hΩ z (N.c y * q.1.2.b)
    have c₂ := hΩ z (N.c y)
    have c₃ := hΩ z q.1.2.b
    rw [map_mul, map_mul, cF, ← hb] at f₁ c₁
    rw [map_mul, ν.c_eq, hp.2.1] at f₁
    rw [cF] at f₂ c₂
    rw [ν.c_eq] at f₂
    rw [← hb] at f₃ c₃
    rw [hp.2.1] at f₃
    rw [map_one, map_one, map_one] at f₄
    have hψ : ∀ i, DegPre.gtφ D' F p'.g.b (ν'.eX (I.e y)) i ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id V)) =
        DegPre.gtφ D F p.g.b (ν.eX y) i := fun i => by
      fin_cases i
      exacts [f₁, f₂, f₃, f₄]
    refine (genRel_iff wD _ _ 1 z).2 ⟨hψ, fun j j₀ h₀ h₁ => ?_⟩
    have v := chart_of_om gD hψ (p'.g.isGen _) (p.g.isGen _) (𝟙 (Sp F)) z (good ν z) (good ν' z) ?_ j₀ j h₀ h₁
    · simp only [Category.id_comp] at v
      rw [map_one, _root_.one_mul]
      exact congrArg Units.val v.symm
    have a : tu z (q.1.2.s y) = _ := Units.ext ((congrArg (toStk z) (hp.2.2 y)).trans (toStk_vF _ _ (good ν z)))
    have a' : tu z (q'.1.2.s (I.e y)) = _ :=
      Units.ext ((congrArg (toStk z) (hp'.2.2 (I.e y))).trans (toStk_vF _ _ (good ν' z)))
    have b := congrArg (tu z) (hr.2 y)
    rw [map_mul, map_mul, map_mul, a, a'] at b
    have d : ∏ i, om wD z ν.J ν'.J (𝟙 (Sp F) ≫ DegPre.gtφ D' F p'.g.b (ν'.eX (I.e y)) i) ^ DegPre.gtε i =
        (Ω z (DegPre.cF D' F (ν'.eX (I.e y)) * p'.g.b))⁻¹ * Ω z (DegPre.cF D' F (ν'.eX (I.e y))) * Ω z p'.g.b *
          (Ω z 1)⁻¹ := by
      simp only [Category.id_comp]
      exact prod_gt p'.g.b _ (om wD z ν.J ν'.J)
    refine Eq.trans ?_ (congrArg (· * _) d.symm)
    have E := fun {s t : ((Sp F).presheaf.stalk z)ˣ} (h : s = t) => congrArg Additive.ofMul h
    have b₁ := E b
    have e₁ := E c₁
    have e₂ := E c₂
    have e₃ := E c₃
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at b₁ e₁ e₂ e₃ ⊢
    linear_combination (norm := abel) e₁ - b₁ - e₂ - e₃
end GlobalTheory.ValuesIdent
