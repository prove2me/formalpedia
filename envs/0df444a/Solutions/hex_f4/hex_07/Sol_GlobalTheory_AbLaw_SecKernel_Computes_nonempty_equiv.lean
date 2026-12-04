-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecKernel.Computes.nonempty_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:24.869394+00:00
-- url     : https://prove2.me/submissions/f9bd2672-f03d-431b-b6b9-423d6f9056a6

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_KernelYoneda_nonempty_equiv
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_AbLaw_SecKernel_appLE_loc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecKernel
open GlobalTheory.KernelYoneda TensorProduct
variable {A : Type} [CommRing A] {X : Scheme.{0}}
variable {f : X ⟶ Spec (CommRingCat.of A)} {M : LB X}
namespace GlobalTheory.AbLaw.SecKernel
namespace Computes
theorem _root_.solution {a b a' b' : ℕ} {D : Matrix (Fin b) (Fin a) A}
    {D' : Matrix (Fin b') (Fin a') A}
    {I : Type} {W : I → X.Opens} {ch : I → M.ι} {le : ∀ i, W i ≤ M.U (ch i)}
    {u : Fin a → ∀ i, Γ(X, W i)} {u' : Fin a' → ∀ i, Γ(X, W i)} (hc : ∀ x, ∃ i, x ∈ W i)
    (h : Computes f M D W ch le u) (h' : Computes f M D' W ch le u') :
    Nonempty (Coker D' ≃ₗ[A] Coker D) := by
  let Rel : ∀ (R : Type) [CommRing R] (_ : A →+* R), (Fin a → R) → (Fin a' → R) → Prop :=
    fun R _ g v w => ∀ i,
      loc (pullback.fst f (Spec.map (CommRingCat.ofHom g))) (pullback.snd _ _) (W i) (fun k => u k i) v =
      loc (pullback.fst f (Spec.map (CommRingCat.ofHom g))) (pullback.snd _ _) (W i) (fun k => u' k i) w
  have key (R : Type) [CommRing R] (g : A →+* R) :
      ∃ e : {v : Fin a → R // (D.map g).mulVec v = 0} ≃ {v : Fin a' → R // (D'.map g).mulVec v = 0},
        ∀ v w, Rel R g v.1 w.1 ↔ e v = w := by
    obtain ⟨E, hE⟩ := h R g _ _ _ (IsPullback.of_hasPullback _ _)
    obtain ⟨E', hE'⟩ := h' R g _ _ _ (IsPullback.of_hasPullback _ _)
    refine ⟨E.trans E'.symm, fun v w => ?_⟩
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    refine ⟨fun hr => Seesaw.sec_ext _ _ _ _ (fun i => le_pull M _ (le i)) (fun y => hc _) fun i => ?_,
      fun hr i => ?_⟩
    · rw [hE, hE', hr i]
    · rw [← hE, ← hE', hr]
  refine KernelYoneda.nonempty_equiv D D' Rel (fun i => by simp [loc]) ?_ ?_ ?_ ?_ ?_
  · intro R S _ _ g p v w hr i
    have hs : Spec.map (CommRingCat.ofHom (p.comp g)) =
        Spec.map (CommRingCat.ofHom p) ≫ Spec.map (CommRingCat.ofHom g) := by
      rw [← Spec.map_comp]; rfl
    let ψ : pullback f (Spec.map (CommRingCat.ofHom (p.comp g))) ⟶ pullback f (Spec.map (CommRingCat.ofHom g)) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom p))
        (by rw [pullback.condition, Category.assoc, hs])
    have e₁ : ψ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have e₂ : ψ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom p) :=
      pullback.lift_snd _ _ _
    have e : pullback.fst f (Spec.map (CommRingCat.ofHom (p.comp g))) ⁻¹ᵁ W i ≤
        ψ ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom g)) ⁻¹ᵁ W i := by
      rw [← Scheme.Hom.comp_preimage, e₁]
    rw [← appLE_loc _ _ _ _ ψ p e₁ e₂ _ e, ← appLE_loc _ _ _ _ ψ p e₁ e₂ _ e, hr i]
  · intro R _ g v hv
    obtain ⟨e, he⟩ := key R g
    exact ⟨_, (e ⟨v, hv⟩).2, (he ⟨v, hv⟩ _).2 rfl⟩
  · intro R _ g v w w' hw hw' h₁ h₂
    obtain ⟨e, he⟩ := key R g
    have h₃ := (he (e.symm ⟨w, hw⟩) ⟨w, hw⟩).2 (e.apply_symm_apply _)
    exact congrArg Subtype.val ((e.apply_symm_apply _).symm.trans ((he (e.symm ⟨w, hw⟩) ⟨w', hw'⟩).1
      fun i => (h₃ i).trans ((h₁ i).symm.trans (h₂ i))))
  · intro R _ g w hw
    obtain ⟨e, he⟩ := key R g
    exact ⟨_, (e.symm ⟨w, hw⟩).2, (he _ ⟨w, hw⟩).2 (e.apply_symm_apply _)⟩
  · intro R _ g v v' w hv hv' h₁ h₂
    obtain ⟨e, he⟩ := key R g
    have h₃ := (he ⟨v, hv⟩ _).2 rfl
    exact congrArg Subtype.val (e.injective ((he ⟨v', hv'⟩ _).1
      fun i => (h₂ i).trans ((h₁ i).symm.trans (h₃ i))).symm)
end Computes
end GlobalTheory.AbLaw.SecKernel
