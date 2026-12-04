-- Prove2me | solution 1 for GlobalTheory.MumfordLocal.coker_dualMap_equiv_residueField_of_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:46:07.894153+00:00
-- url     : https://prove2.me/submissions/1113784b-e887-4fd3-966f-3cc2a6610209

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_9c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijOnKerAndExactOfQuasiIsoBaseChange
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_d7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CyclicIdeal
import Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
import Theorems.hex_75.hex_b4.Thm_GlobalTheory_MumfordLocal_coker_dualMap_equiv
import Theorems.hex_f9.hex_97.Thm_GlobalTheory_MumfordLocal_triv_of_origin
import Theorems.hex_70.hex_de.Thm_GlobalTheory_MumfordLocal_isPullback_whiskerRight
import Theorems.hex_9a.hex_92.Thm_GlobalTheory_MumfordLocal_eq_origin_of_triv
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_AbLaw_CubeOpen_bijective_appTop
import Theorems.hex_11.hex_aa.Thm_GlobalTheory_AbLaw_CubeOpen_triv_pull_pull
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_52.hex_52.Thm_GlobalTheory_KerPow_pull_iff
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_e1.hex_41.Thm_GlobalTheory_UU_SecCyclic_cyclic_ideal
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.MumfordLocal
namespace GlobalTheory.MumfordLocal
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (R : Type) [CommRing R] (t₀ : Spec (CommRingCat.of R) ⟶ P.A.left) (χ₀ : R →+* K) (O : Type) [CommRing O] [IsLocalRing O] [Algebra R O] [(RingHom.ker χ₀).IsPrime] [IsLocalization.AtPrime O (RingHom.ker χ₀)] (t : Spec (CommRingCat.of O) ⟶ P.A.left) (Y : Scheme.{0}) (π : Y ⟶ (P.A ⊗ P.A).left) (f : Y ⟶ Spec (CommRingCat.of O)), IsPullback π f (fst P.A P.A).left t → IsOpenImmersion t₀ → Spec.map (CommRingCat.ofHom χ₀) ≫ t₀ = η[P.A].left → t = Spec.map (CommRingCat.ofHom (algebraMap R O)) ≫ t₀ → ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Y.Opens) (C : CochainComplex (ModuleCat.{0} O) ℕ) (φ : C ⟶ cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → (∀ p, Module.Free O (C.X p) ∧ Module.Finite O (C.X p)) → (∀ (R' : Type) [CommRing R'] [Algebra O R'], QuasiIso (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap O R')).mapHomologicalComplex _).map φ)) → Nonempty ((Module.Dual O (C.X 0) ⧸ LinearMap.range (C.d 0 1).hom.dualMap) ≃ₗ[O] IsLocalRing.ResidueField O) := by
  intro K _ _ P R _ t₀ χ₀ O _ _ _ _ _ t Y π f H ht₀ hχ ht κ _ _ D C φ hD hc hC hφ
  obtain ⟨-, hsep, -, hcl, hsurj, HA⟩ := (AbProj.abelian_projective_baseChange K P).2 O t Y π f H
  have hM : ((translDiff P.A P.L (𝟙 P.A)).pull π).IsLB := LB.isLB_pull (LB.isLB_linComb P.isLB _ _) π
  haveI : Y.IsSeparated := ⟨by
    rw [← terminal.comp_from f]
    infer_instance⟩
  have hD' : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i) := fun s hs => by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hD i
    | cons i s hi _ ih =>
      rw [Finset.cons_eq_insert, Finset.iInf_insert]
      exact (hD i).inf ih
  haveI := fun p => (hC p).1
  haveI := fun p => (hC p).2
  let χ : O →+* K := IsLocalization.lift (M := (RingHom.ker χ₀).primeCompl) (g := χ₀)
    fun y => Ne.isUnit y.2
  have hχ₀ : χ.comp (algebraMap R O) = χ₀ := IsLocalization.lift_comp _
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker χ₀) O
  have hker : IsLocalRing.maximalIdeal O ≤ RingHom.ker χ := by
    rw [← hm, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hχ₀]
  have hloc : IsLocalHom χ := ⟨fun a ha => by
    by_contra h
    exact ha.ne_zero (hker h)⟩
  have horig : Spec.map (CommRingCat.ofHom χ) ≫ t = η[P.A].left := by
    rw [ht, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hχ₀, hχ]
  have H₀ := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom χ))
  have htriv : Triv (((translDiff P.A P.L (𝟙 P.A)).pull π).pull
      (pullback.fst f (Spec.map (CommRingCat.ofHom χ)))) :=
    CubeOpen.triv_pull_pull _ _ (triv_of_origin P.A P.L P.isLB _ (pullback.snd _ _) (by
      rw [Category.assoc, H.w, H₀.w_assoc, horig]))
  obtain ⟨I, ⟨e⟩, hI⟩ := UU.SecCyclic.cyclic_ideal O Y f _ hM
    (perfOfBases φ hM hc hD' hφ (Module.finBasis O _) (Module.finBasis O _) (Module.finBasis O _))
    hcl hsurj K χ hloc _ _ _ H₀
    (CubeOpen.bijective_appTop globalFns_holds P.A P.isAb (H₀.paste_horiz HA)) htriv
  have h₁ : I ≤ IsLocalRing.maximalIdeal O := ((hI K χ _ _ _ H₀).1 htriv).trans
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top χ))
  have h₂ : IsLocalRing.maximalIdeal O ≤ I := by
    let x : Over.mk ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t) ≫ P.A.hom) ⟶ P.A :=
      Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t) rfl
    have Hx := isPullback_whiskerRight P.A x
    let π' := H.lift (x ▷ P.A).left
      ((fst _ P.A).left ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Hx.w.trans (Category.assoc _ _ _).symm)
    have hπ : π' ≫ π = (x ▷ P.A).left := H.lift_fst _ _ _
    have H' : IsPullback π' (fst _ P.A).left f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      IsPullback.of_right (by rw [hπ]; exact Hx) (H.lift_snd _ _ _) H
    have h₃ := (KerPow.pull_iff _ _ _).1 ((hI _ _ _ _ _ H').2 (Ideal.mk_ker (I := I)).ge)
    have h₄ := eq_origin_of_triv P.A P.L P.ktriv x (h₃.pull (𝟙 _) fun _ => by
      rw [Category.id_comp, hπ])
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t) ≫ P.A.hom)
    have h₅ : Spec.map (CommRingCat.ofHom (algebraMap R O) ≫ CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom χ₀ ≫ ψ) := by
      rw [← cancel_mono t₀, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ← ht, hχ, hψ]
      exact h₄
    rw [← hm, Ideal.map_le_iff_le_comap]
    intro r hr
    have h₆ : Ideal.Quotient.mk I (algebraMap R O r) = ψ.hom (χ₀ r) :=
      congrArg (fun q => q.hom r) (Spec.map_injective h₅)
    rw [show χ₀ r = 0 from hr, map_zero] at h₆
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).1 h₆
  obtain ⟨e'⟩ := coker_dualMap_equiv (Module.finBasis O (C.X 0)) (Module.finBasis O (C.X 1))
    (C.d 0 1).hom
  exact ⟨(e'.trans e).trans (Submodule.quotEquivOfEq _ _ (le_antisymm h₁ h₂))⟩
end GlobalTheory.MumfordLocal
