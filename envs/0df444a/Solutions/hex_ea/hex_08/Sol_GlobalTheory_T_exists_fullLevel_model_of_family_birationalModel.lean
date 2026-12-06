-- Prove2me | solution 1 for GlobalTheory.T.exists_fullLevel_model_of_family_birationalModel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:05.424941+00:00
-- url     : https://prove2.me/submissions/202e4cbb-0c64-41f7-9083-5d71abf45fb8

import Mathlib
import Definitions.hex_e5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFullLevelModelOfFamilyBirationalModel
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_4c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFullLevelModelOfFamilyBirationalModelStatement
import Theorems.hex_01.hex_ee.Thm_GlobalTheory_BaseRing_finiteType_RZ
import Theorems.hex_74.hex_39.Thm_GlobalTheory_BaseRing_isDedFrac_RZ
import Theorems.hex_e1.hex_7f.Thm_GlobalTheory_BaseRing_isDedekindDomain_RZ
import Theorems.hex_ae.hex_49.Thm_GlobalTheory_FamAut_eq_id
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_FamAut_eq_of_sub
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FamAut_exists_endo
import Theorems.hex_c8.hex_96.Thm_GlobalTheory_FamAut_exists_extend
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_FamAut_exists_inv_mod
import Theorems.hex_6a.hex_96.Thm_GlobalTheory_FamAut_exists_restrict
import Theorems.hex_9a.hex_fe.Thm_GlobalTheory_FamAut_geomAt_iff
import Theorems.hex_92.hex_1e.Thm_GlobalTheory_FinEt_exists_algClosed_point
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_LevelFibre_sab_cast
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_ModFam_exists_cancel
import Theorems.hex_54.hex_9b.Thm_GlobalTheory_ModFam_exists_isLev
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_ModFam_exists_sabPull
import Theorems.hex_e0.hex_61.Thm_GlobalTheory_ModFam_fullObj_pull
import Theorems.hex_a7.hex_bb.Thm_GlobalTheory_ModFam_isFinite_of_full
import Theorems.hex_ef.hex_6d.Thm_GlobalTheory_ModFam_sec_cancel
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Models_RZ_rt_coe
import Theorems.hex_fb.hex_46.Thm_GlobalTheory_Models_exists_two_auxiliary_inert_odd_primes_coprime_level
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_Models_fullObj_of_obj
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_52.hex_46.Thm_GlobalTheory_ObjComp_sec_comp
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_13.hex_fd.Thm_GlobalTheory_T_abelian_locus_open_family_over_level
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_TopOfFamily_asIdeal_spMap
import Theorems.hex_1f.hex_75.Thm_GlobalTheory_TopOfFamily_cancel_of_eq
import Theorems.hex_bb.hex_cc.Thm_GlobalTheory_TopOfFamily_comp_eq_of_dense
import Theorems.hex_ba.hex_55.Thm_GlobalTheory_TopOfFamily_comp_of_eq
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_TopOfFamily_eq_of_isInc
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_TopOfFamily_eq_of_level
import Theorems.hex_21.hex_cb.Thm_GlobalTheory_TopOfFamily_exists_finite_lift
import Theorems.hex_13.hex_62.Thm_GlobalTheory_TopOfFamily_exists_inc
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_TopOfFamily_exists_iso
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_TopOfFamily_exists_section
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_TopOfFamily_genericPoints_subset
import Theorems.hex_09.hex_f5.Thm_GlobalTheory_TopOfFamily_isReduced_of_normal
import Theorems.hex_e8.hex_e4.Thm_GlobalTheory_TopOfFamily_isSeparated
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_TopOfFamily_range_j_subset
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_ZM_FullLevel_lft_of_qproj
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.ObjDesc
open GlobalTheory.ObjPull
end GlobalTheory.ObjDesc
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory.FamAut GlobalTheory.LevelFibre
theorem GlobalTheory.famCore_exists_aut : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (l : Level H) (Xo : Moduli D l) (β : RZ H n N →+* KA l) (a : Xo.X ⟶ MM) (ν₀ : SABMap Xo.univ.t tM a) (h : a ≫ sM = Xo.s ≫ spMap β) (r : Xo.X ≅ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t r.hom) (g : D.La →ₗ[𝓞 E] D.La) (σ : KA l ≃+* KA l), 1 ≤ D.p + D.q → l.A = N → n.Prime → Odd n → (∃ j, 1 ≤ j ∧ N = n ^ j) → IsInc (RZ H n N).subtype (KA l).val.toRingHom β → FamCore D sM tM lev → Surjective (pullback.lift a _ h) → (∀ x, (Xo.univ.etaA x).left ≫ ν₀.φ = a ≫ (lev x).left) → σ (baseKA l).ρ = (baseKA l).ρ → r.hom ≫ Xo.s = Xo.s ≫ spMap σ.toRingHom → (∀ x, (Xo.univ.etaA (g x)).left ≫ ν.φ = r.hom ≫ (Xo.univ.etaA x).left) → ∃ (ρ : MM ≅ MM) (_ : SABMap tM tM ρ.hom) (σ₀ : RZ H n N ≃+* RZ H n N), a ≫ ρ.hom = r.hom ≫ a ∧ ρ.hom ≫ sM = sM ≫ spMap σ₀.toRingHom ∧ σ₀ (RZ.rt H n N) = RZ.rt H n N := by
  rintro - - E _ _ _ H D n N MM sM tM lev l Xo β a ν₀ h r ν g σ - rfl hn - ⟨j, -, hj⟩ hβ F hsurj h₀ hσ hr hν
  rcases isEmpty_or_nonempty Xo.X with hX | ⟨⟨p⟩⟩
  · exact ⟨Iso.refl _, ObjComp.sabMapId tM, RingEquiv.refl _, (isInitialOfIsEmpty (X := Xo.X)).hom_ext _ _,
      (Category.id_comp _).trans (by rw [show spMap (RingEquiv.refl (RZ H n l.A)).toRingHom = 𝟙 _ from Spec.map_id _,
        Category.comp_id]), rfl⟩
  have hd := (BaseRing.isDedFrac_RZ E H l n j hn.pos hj.dvd).2.2 β hβ
  have hinj : Function.Injective β := fun x y e => Subtype.ext ((hβ x).symm.trans ((congrArg Subtype.val e).trans (hβ y)))
  have := BaseRing.isDedekindDomain_RZ l hn.pos hj.dvd
  have := FullLevel.lft_of_qproj F.qproj
  have : IsLocallyNoetherian MM := LocallyOfFiniteType.isLocallyNoetherian sM
  have hsm := Xo.smooth
  have hsm' : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
  obtain ⟨hred, -, hnoe⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ Xo.s hsm'

  obtain ⟨τ, hτ⟩ := exists_restrict l n β hβ σ.toRingHom hσ
  obtain ⟨τ', hτ'⟩ := exists_restrict l n β hβ σ.symm.toRingHom (σ.symm_apply_eq.2 hσ.symm)
  have hτx : ∀ x, β (τ x) = σ (β x) := fun x => RingHom.congr_fun hτ x
  have hτx' : ∀ x, β (τ' x) = σ.symm (β x) := fun x => RingHom.congr_fun hτ' x
  let σ₀ : RZ H n l.A ≃+* RZ H n l.A := RingEquiv.ofRingHom τ τ'
    (RingHom.ext fun x => hinj (by simp [hτx, hτx'])) (RingHom.ext fun x => hinj (by simp [hτx, hτx']))
  have hσ₀ : β.comp σ₀.toRingHom = σ.toRingHom.comp β := hτ
  have hra : r.hom ≫ a ≫ sM = a ≫ sM ≫ spMap σ₀.toRingHom := by
    rw [← Category.assoc a, h, reassoc_of% hr, Category.assoc, ← spMap_comp, ← spMap_comp, hσ₀]
  have hss : spMap σ₀.toRingHom ≫ spMap σ₀.symm.toRingHom = 𝟙 _ := by
    rw [← spMap_comp, RingEquiv.toRingHom_comp_symm_toRingHom, spMap_id']
  have hss' : spMap σ₀.symm.toRingHom ≫ spMap σ₀.toRingHom = 𝟙 _ := by
    rw [← spMap_comp, RingEquiv.symm_toRingHom_comp_toRingHom, spMap_id']
  have hra' : r.inv ≫ a ≫ sM = a ≫ sM ≫ spMap σ₀.symm.toRingHom := by
    rw [Iso.inv_comp_eq, reassoc_of% hra, hss, Category.comp_id]

  have hl : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (x : Sp k ⟶ MM), ∃ y, y ≫ a = x := by
    intro k _ _ _ x
    obtain ⟨δ, hδ⟩ := exists_spMap (x ≫ sM)
    obtain ⟨gam, rfl⟩ := exists_extend l n β hβ hd δ
    have : LocallyOfFiniteType (pullback.lift a _ h ≫ pullback.snd _ _) := by
      rw [pullback.lift_snd]; infer_instance
    have := locallyOfFiniteType_of_comp (pullback.lift a _ h) (pullback.snd _ _)
    obtain ⟨y, hy⟩ := ObjDesc.exists_geomPt_lift (pullback.lift a _ h) k
      (pullback.lift x (spMap gam) (hδ.trans (spMap_comp _ _)))
    refine ⟨y, ?_⟩
    have := hy =≫ pullback.fst _ _
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this

  have o₁ := fullObj_of_obj Xo.s Xo.univ β hβ
  have o₂ : FullObj D (r.hom ≫ a ≫ sM) Xo.univ.t (fun x => Xo.univ.etaA (g x)) := by
    refine ⟨o₁.proper, o₁.ample, o₁.ktriv, fun x y => by rw [map_add, o₁.add], fun x => by rw [map_nsmul, o₁.ker],
      fun k _ _ _ x δ hx => ?_⟩
    exact (geomAt_iff ν hν x _ _).2 (o₁.geom k _ δ (by rw [← hx, ← h, Category.assoc]))

  let k := AlgebraicClosure (Xo.X.residueField p)
  let y : Sp k ⟶ Xo.X := spMap (algebraMap (Xo.X.residueField p) k) ≫ Xo.X.fromSpecResidueField p
  obtain ⟨gam, -⟩ := exists_spMap (y ≫ Xo.s)
  have : CharZero k := (RingHom.charZero_iff gam.injective).1 inferInstance
  obtain ⟨δ₁, e₁⟩ := exists_spMap (y ≫ Xo.s ≫ spMap β)
  obtain ⟨δ₂, e₂⟩ := exists_spMap (y ≫ r.hom ≫ a ≫ sM)
  obtain ⟨-, I, -, hI⟩ := o₁.geom k y δ₁ e₁
  obtain ⟨-, J, -, hJ⟩ := o₂.geom k y δ₂ e₂
  obtain ⟨g', ga, gk, gr, gl⟩ := exists_inv_mod I J l.A_pos g.toAddMonoidHom fun x => (hI _).symm.trans (hJ x)
  obtain ⟨i, hi⟩ := sab_cast r.inv_hom_id.symm (ObjComp.sabMapId Xo.univ.t)
  obtain ⟨mu, hmu⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ r.hom r.inv ν i
  have hmu' : mu.φ ≫ ν.φ = 𝟙 _ := hmu.symm.trans hi
  have hmul : ∀ x, (Xo.univ.etaA (g' x)).left ≫ mu.φ = r.inv ≫ (Xo.univ.etaA x).left := fun x => by
    refine ObjComp.sec_cancel ν.cart.1 mu.cart.1.w (Over.w _) (Over.w _)
      (((congrArg (fun q => q.left ≫ ν.φ) (eq_of_sub o₁.add o₁.ker (gr x))).symm.trans (hν (g' x)))) ?_
    rw [r.inv_hom_id]
    exact (congrArg _ hmu').trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨ρ, ν₁, hρ, hν₁⟩ := exists_endo F ν₀ h₀ hl ν (g := g) (fun x y => ⟨0, by simp⟩)
    (fun x => ⟨g x, map_nsmul _ _ _⟩) hν σ₀ hra
  obtain ⟨ρ', ν₂, hρ', hν₂⟩ := exists_endo F ν₀ h₀ hl mu ga gk hmul σ₀.symm hra'
  refine ⟨⟨ρ, ρ', eq_id F ν₁ ν₂ hν₁ hν₂ gr ?_, eq_id F ν₂ ν₁ hν₂ hν₁ gl ?_⟩, ν₁, σ₀, ?_, hρ, hinj ?_⟩
  · rw [hρ', reassoc_of% hρ, hss, Category.comp_id]
  · rw [hρ, reassoc_of% hρ', hss', Category.comp_id]
  · have hf : Flat (spMap β) := by
      letI := β.toAlgebra
      have := hd.2.2
      exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (KA l) (nonZeroDivisors (RZ H n l.A))))
    have hfl : Flat (r.hom ≫ a ≫ sM) := by rw [h]; infer_instance
    obtain ⟨m₁, hm₁⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν₁ ν₀
    obtain ⟨m₂, hm₂⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν₀ ν
    refine (F.rep _ _ _ _ hred hnoe hfl o₂).unique ⟨?_, m₁, fun x => ?_⟩ ⟨Category.assoc _ _ _, m₂, fun x => ?_⟩
    · rw [hra, Category.assoc, hρ]
    · rw [hm₁]; exact ObjComp.sec_comp (hν₁ x) (h₀ (g x))
    · rw [hm₂]; exact ObjComp.sec_comp (h₀ x) (hν x)
  · have hρt : β (RZ.rt H n l.A) = (baseKA l).ρ := Subtype.ext ((hβ _).trans (RZ.rt_coe _ _))
    exact (hτx _).trans (by rw [hρt, hσ])
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fullLevelChange_acts_on_unitaryFamily : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (l : Level H) (Xo : Moduli D l) (β : RZ H n N →+* KA l) (a : Xo.X ⟶ MM) (ν₀ : SABMap Xo.univ.t tM a) (h : a ≫ sM = Xo.s ≫ spMap β) (r : Xo.X ≅ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t r.hom) (g : D.La →ₗ[𝓞 E] D.La) (σ : KA l ≃+* KA l), 1 ≤ D.p + D.q → l.A = N → n.Prime → Odd n → (∃ j, 1 ≤ j ∧ N = n ^ j) → IsInc (RZ H n N).subtype (KA l).val.toRingHom β → FamCore D sM tM lev → Surjective (pullback.lift a _ h) → (∀ x, (Xo.univ.etaA x).left ≫ ν₀.φ = a ≫ (lev x).left) → σ (baseKA l).ρ = (baseKA l).ρ → r.hom ≫ Xo.s = Xo.s ≫ spMap σ.toRingHom → (∀ x, (Xo.univ.etaA (g x)).left ≫ ν.φ = r.hom ≫ (Xo.univ.etaA x).left) → ∃ (ρ : MM ≅ MM) (_ : SABMap tM tM ρ.hom) (σ₀ : RZ H n N ≃+* RZ H n N), a ≫ ρ.hom = r.hom ≫ a ∧ ρ.hom ≫ sM = sM ≫ spMap σ₀.toRingHom ∧ σ₀ (RZ.rt H n N) = RZ.rt H n N := by
  first | exact @GlobalTheory.famCore_exists_aut | exact GlobalTheory.famCore_exists_aut | (intros; apply GlobalTheory.famCore_exists_aut <;> assumption)
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory.ModFam
theorem GlobalTheory.moduli_finite_surjective_over_family : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (l : Level H) (Xo : Moduli D l) (β : RZ H n N →+* KA l), l.A = N → n.Prime → Odd n → (∃ j, 1 ≤ j ∧ N = n ^ j) → N.Coprime l.M → IsInc (RZ H n N).subtype (KA l).val.toRingHom β → FamCore D sM tM lev → ∃ (a : Xo.X ⟶ MM) (ν : SABMap Xo.univ.t tM a) (h : a ≫ sM = Xo.s ≫ spMap β), (∀ x, (Xo.univ.etaA x).left ≫ ν.φ = a ≫ (lev x).left) ∧ IsFinite (pullback.lift a _ h) ∧ Surjective (pullback.lift a _ h) := by
  intro _ _ E _ _ _ H D n N MM sM tM lev l Xo β hA hn _ ⟨j, _, hj⟩ hc hβ F
  subst hA
  have := Xo.smooth
  have hsm : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  obtain ⟨hred, -, hnoe⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ _ hsm
  have hfl : Flat (spMap β) := by
    obtain ⟨-, -, hfr⟩ := (GlobalTheory.BaseRing.isDedFrac_RZ E H l n j hn.pos hj.dvd).2.2 β hβ
    letI := β.toAlgebra
    exact Flat.SpecMap_iff.2 (IsLocalization.flat (KA l) (nonZeroDivisors (RZ H n l.A)))
  obtain ⟨a, ⟨h, ν, hν⟩, -⟩ := F.rep Xo.X (Xo.s ≫ spMap β) Xo.univ.t Xo.univ.etaA hred hnoe inferInstance
    (fullObj_of_obj Xo.s Xo.univ β hβ)
  refine ⟨a, ν, h, hν, ?_, ⟨fun y => ?_⟩⟩
  · obtain ⟨tY, ⟨m⟩⟩ := exists_sabPull (pullback.fst sM (spMap β)) tM
    have oY : FullObj D (pullback.snd sM (spMap β) ≫ spMap β) tY _ :=
      (pullback.condition (f := sM) (g := spMap β)) ▸ fullObj_pull F.obj m
    obtain ⟨q, hq⟩ := exists_cancel (pullback.lift_fst a _ h) m ν
    have : IsSeparated sM := by
      obtain ⟨N, i, hi, -, rfl⟩ := F.qproj
      have : IsSeparated (PSpace.str (RZ H n l.A) N) := by
        unfold PSpace.str
        infer_instance
      infer_instance
    refine isFinite_of_full hc hβ Xo oY _ (pullback.lift_snd _ _ _) q fun x => sec_cancel m q _ _ ?_
    rw [← hq, hν]
    exact ((congrArg (_ ≫ ·) (GlobalTheory.ObjPull.secPull_left m.cart _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))).symm
  · obtain ⟨k, _, _, z, hz⟩ := GlobalTheory.FinEt.exists_algClosed_point _ y
    have : CharZero k :=
      (RingHom.charZero_iff (Spec.preimage (z ≫ pullback.snd sM (spMap β))).hom.injective).1 inferInstance
    obtain ⟨t, ⟨m⟩⟩ := exists_sabPull (z ≫ pullback.fst sM (spMap β)) tM
    have e : (z ≫ pullback.fst sM (spMap β)) ≫ sM = (z ≫ pullback.snd sM (spMap β)) ≫ spMap β := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have o : FullObj D ((z ≫ pullback.snd sM (spMap β)) ≫ spMap β) t _ := e ▸ fullObj_pull F.obj m
    obtain ⟨χ, hχ⟩ := exists_isLev o l
    obtain ⟨f, ⟨hf, ⟨p⟩⟩, -⟩ := Xo.rep (Sp k) _ inferInstance (objOfFull hc hβ o hχ)
    obtain ⟨r, hr⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν p.toSABMap
    have e₁ : f ≫ a = z ≫ pullback.fst sM (spMap β) :=
      (F.rep (Sp k) _ t _ inferInstance inferInstance inferInstance o).unique
        ⟨by rw [Category.assoc, h, ← Category.assoc, hf], r, fun x => by
          refine (congrArg _ hr).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (p.etaA x))).trans ?_)
          rw [Category.assoc, Category.assoc]
          exact congrArg _ (hν x)⟩
        ⟨e, m, fun x => GlobalTheory.ObjPull.secPull_left m.cart _⟩
    have e₂ : f ≫ pullback.lift a _ h = z := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, e₁]
      · rw [Category.assoc, pullback.lift_snd, hf]
    obtain ⟨u, hu⟩ : y ∈ Set.range z := by rw [hz]; rfl
    exact ⟨f u, by rw [← Scheme.Hom.comp_apply, e₂, hu]⟩
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.moduli_finite_surjective_over_generic_family : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (l : Level H) (Xo : Moduli D l) (β : RZ H n N →+* KA l), l.A = N → n.Prime → Odd n → (∃ j, 1 ≤ j ∧ N = n ^ j) → N.Coprime l.M → IsInc (RZ H n N).subtype (KA l).val.toRingHom β → FamCore D sM tM lev → ∃ (a : Xo.X ⟶ MM) (ν : SABMap Xo.univ.t tM a) (h : a ≫ sM = Xo.s ≫ spMap β), (∀ x, (Xo.univ.etaA x).left ≫ ν.φ = a ≫ (lev x).left) ∧ IsFinite (pullback.lift a _ h) ∧ Surjective (pullback.lift a _ h) := by
  first | exact @GlobalTheory.moduli_finite_surjective_over_family | exact GlobalTheory.moduli_finite_surjective_over_family | (intros; apply GlobalTheory.moduli_finite_surjective_over_family <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
namespace GlobalTheory.TopOfFamily
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_top : GlobalTheory.LN.HomExtSt → Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (m : ℕ) (C : ZOn sM tM m), 1 ≤ D.p + D.q → AuxiliaryInertOddPrime H n → (∃ j, 1 ≤ j ∧ N = n ^ j) → 0 < m → FamCore D sM tM lev → SiegClause D sM tM lev → ∃ T : Top Xo n N, Nonempty (GlobalTheory.LN.AmpFrames T.t.G T.t.PP.L (m ^ 2)) := by
  intro hH hL hL2 E _ _ _ H D Xo n N MM sM tM lev m C hD hn hN hm F hS
  obtain ⟨U, hU, -⟩ := C.good.1
  obtain ⟨u, tU, mU, mM, hu, ufin, usurj, ⟨W₀, hW₀, hiso⟩, hj⟩ :=
    GlobalTheory.T.abelian_locus_open_family_over_level hH hL hL2 E H D n N MM sM tM lev m C U hn.1 (hN.imp fun _ h => h.2) hm F hU
  obtain ⟨i, hio, hi, hi'⟩ := exists_section u W₀
  have hab := F.obj.proper
  have hft := BaseRing.finiteType_RZ H n N
  have hnoeth : IsNoetherianRing (RZ H n N) := Algebra.FiniteType.isNoetherianRing ℤ _
  have hodd : Odd N := by
    obtain ⟨j, -, rfl⟩ := hN
    exact hn.2.1.pow
  have h3 : 3 ≤ N := by
    obtain ⟨j, hj, rfl⟩ := hN
    have h2 := hn.1.two_le
    obtain ⟨c, hc⟩ := hn.2.1
    exact le_trans (by omega) (Nat.le_self_pow (by omega) n)
  have hgen : ∀ {l : Level H} (β : RZ H n N →+* KA l), Function.Injective β → ∀ {T : Scheme.{0}} (f : T ⟶ MM)
      (c : T ⟶ Sp (KA l)), f ≫ sM = c ≫ spMap β → Set.range f ⊆ Set.range W₀.ι := by
    rintro l β hβ T f c h _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine hW₀ _ ?_
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    exact asIdeal_spMap β hβ _
  have key : ∀ l : Level H, l.A = N → ∃ (β : RZ H n N →+* KA l) (b : (Xo l).X ⟶ W₀.toScheme)
      (ν : SABMap (Xo l).univ.t tM (b ≫ W₀.ι)) (ν' : SABMap (Xo l).univ.t tU (b ≫ i))
      (ν'' : SABMap (Xo l).univ.t C.t (b ≫ i ≫ U.ι)) (h : (b ≫ W₀.ι) ≫ sM = (Xo l).s ≫ spMap β),
      IsInc (RZ H n N).subtype (KA l).val.toRingHom β ∧ Function.Injective β ∧ Flat (spMap β) ∧
      ν.φ = ν'.φ ≫ mM.φ ∧ ν''.φ = ν'.φ ≫ mU.φ ∧
      (∀ x, ((Xo l).univ.etaA x).left ≫ ν.φ = (b ≫ W₀.ι) ≫ (lev x).left) ∧
      IsFinite (pullback.lift _ _ h) ∧ Surjective (pullback.lift _ _ h) := by
    intro l h
    obtain ⟨-, β, hβ, hinj, hfl⟩ := exists_inc hn.1 hN l h
    have hc : N.Coprime l.M := by
      obtain ⟨j, -, rfl⟩ := hN
      exact ((exists_two_auxiliary_inert_odd_primes_coprime_level E H).2 n hn l).pow_left j
    obtain ⟨a, ν, ha, h₁, h₂, h₃⟩ := GlobalTheory.T.moduli_finite_surjective_over_generic_family hL hL2 E H D n N MM sM tM lev l (Xo l) β h hn.1 hn.2.1 hN hc hβ F
    obtain ⟨b, rfl⟩ : ∃ b, b ≫ W₀.ι = a := ⟨_, IsOpenImmersion.lift_fac W₀.ι a (hgen β hinj a _ ha)⟩
    obtain ⟨ν', hν'⟩ := cancel_of_eq (g := b ≫ i) mM ν (by rw [Category.assoc, hi])
    obtain ⟨ν'', hν''⟩ := comp_of_eq mU ν' (Category.assoc _ _ _)
    exact ⟨β, b, ν, ν', ν'', ha, hβ, hinj, hfl, hν', hν'', h₁, h₂, h₃⟩
  choose β b ν ν' ν'' hb hβ hinj hfl hν hν' hlev hfin hsurj using key
  refine ⟨{
    Z := C.Z, s := C.s, normal := C.normal, proj := C.proj, flat := C.flat, t := C.t, qproj := C.qproj
    good := C.good, ga := genericPoints_subset C, a := fun l h => b l h ≫ i ≫ U.ι, m := ν''
    fin := ?_, compat := ?_, sym := ?_, U := U, U_eq := hU, MM := MM, sM := sM, tM := tM, lev := lev
    MM_red := F.red, MM_flat := F.flat, MM_ab := hab, u := u, u_over := hu, u_fin := ufin, u_surj := usurj
    u_gen := ⟨W₀, hW₀, hiso⟩, tU := tU, mU := mU, mM := mM, lev_eq := ?_, sieg := hS }, ⟨C.amp⟩⟩
  · intro l h β' hβ'
    obtain rfl := eq_of_isInc (hβ l h) hβ'
    obtain ⟨f, hf⟩ := exists_finite_lift U C.s sM (spMap (β l h)) u hu W₀.ι i hi hi'
      (hgen _ (hinj l h) _ _ pullback.condition) (b l h) (Xo l).s (hb l h) (hfin l h) (hsurj l h)
    exact ⟨_, f, by rw [← hU]; rfl, hf⟩
  · intro l l' h h' r κ k hk hr hκ
    have hkβ : k.comp (β l h) = β l' h' :=
      eq_of_isInc (i := (RZ H n N).subtype) (fun x => (hk _).trans (hβ l h x)) (hβ l' h')
    obtain ⟨κ', hκ'⟩ := comp_of_eq (ν l h) κ rfl
    have := hfl l' h'
    obtain ⟨e₁, e₂⟩ := eq_of_level hL h3 hodd F h' (Xo l') (hβ l' h') κ' (ν l' h')
      (by rw [Category.assoc, hb, reassoc_of% hr, spMap_comp, hkβ]) (hb l' h')
      (fun x => by rw [hκ', reassoc_of% hκ x, hlev, Category.assoc r]) (hlev l' h')
    have e₃ : r ≫ b l h = b l' h' := by rwa [← cancel_mono W₀.ι, Category.assoc]
    refine ⟨by rw [reassoc_of% e₃], ?_⟩
    have e₄ : κ.φ ≫ (ν' l h).φ = (ν' l' h').φ := by
      apply mM.cart.1.hom_ext
      · rw [Category.assoc]
        exact (congrArg (κ.φ ≫ ·) (hν l h).symm).trans (hκ'.symm.trans (e₂.trans (hν l' h')))
      · rw [Category.assoc, (ν' l h).cart.1.w, (ν' l' h').cart.1.w, reassoc_of% κ.cart.1.w, reassoc_of% e₃]
    rw [hν', hν', reassoc_of% e₄]
  · intro l h r κ g σ hσ hr hκ
    obtain ⟨ρ, mu, σ₀, h₁, h₂, -⟩ := GlobalTheory.T.fullLevelChange_acts_on_unitaryFamily hL hL2 E H D n N MM sM tM lev l (Xo l) (β l h) _ (ν l h) (hb l h) r κ g σ
      hD h hn.1 hn.2.1 hN (hβ l h) F (hsurj l h) (hlev l h) hσ hr hκ
    obtain ⟨W', e₁, e₂, τ, hd, he, hτ⟩ := exists_iso C hH (exists_inc hn.1 hN l h).1 hft ρ mu σ₀ h₂
    obtain ⟨j', hj'⟩ : ∃ j', j' ≫ U.ι = C.j :=
      ⟨_, IsOpenImmersion.lift_fac U.ι C.j (by rw [Scheme.Opens.range_ι, hU]; exact range_j_subset C)⟩
    have hju := hj j' hj'
    have := isSeparated C
    have := isReduced_of_normal C.normal
    rw [← hj'] at hd hτ
    refine ⟨τ, ?_⟩
    rw [← Category.assoc r.hom]
    exact comp_eq_of_dense U.ι u W₀.ι i hi hi' j' e₁ e₂ ρ (by rw [reassoc_of% hju, hju, he]) τ.hom hτ _ _
      (by simpa only [Category.assoc] using h₁)
  · intro l h a' x y ha hy
    have e : a' = b l h ≫ i := by rw [← cancel_mono U.ι, ha, Category.assoc]
    have : Mono mU.φ := MorphismProperty.of_isPullback (P := .monomorphisms _) mU.cart.1.flip
      (inferInstanceAs (Mono U.ι))
    have e' : y = ((Xo l).univ.etaA x).left ≫ (ν' l h).φ := by
      rw [← cancel_mono mU.φ, hy, hν', Category.assoc]
    rw [e', Category.assoc, ← hν, hlev, e, Category.assoc, Category.assoc, reassoc_of% hi]
end GlobalTheory.TopOfFamily
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.LN.HomExtSt → Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (m : ℕ) (C : ZOn sM tM m), 1 ≤ D.p + D.q → AuxiliaryInertOddPrime H n → (∃ j, 1 ≤ j ∧ N = n ^ j) → 0 < m → FamCore D sM tM lev → SiegClause D sM tM lev → ∃ T : Top Xo n N, Nonempty (GlobalTheory.LN.AmpFrames T.t.G T.t.PP.L (m ^ 2)) := by
  first | exact @GlobalTheory.TopOfFamily.exists_top | exact GlobalTheory.TopOfFamily.exists_top | (intros; apply GlobalTheory.TopOfFamily.exists_top <;> assumption)
