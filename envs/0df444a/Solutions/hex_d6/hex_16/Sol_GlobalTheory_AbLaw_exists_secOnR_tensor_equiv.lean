-- Prove2me | solution 1 for GlobalTheory.AbLaw.exists_secOnR_tensor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:49.837223+00:00
-- url     : https://prove2.me/submissions/f592622e-5bdc-4c36-956c-63df89ca761f

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_c3.hex_f5.Thm_GlobalTheory_AbLaw_ExtProd_exists_tensor_addEquiv
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_32.hex_44.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_bijective
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_AbLaw_ExtProd_isAffineOpen_inf
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AbLaw_ExtProd_isPushout_prod
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open ExtProd
namespace GlobalTheory.AbLaw
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Y Y' Z : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (f' : Y' ⟶ Spec (CommRingCat.of R)) (p₁ : Z ⟶ Y) (p₂ : Z ⟶ Y') (M : LB Y) (M' : LB Y'), IsPullback p₁ p₂ f f' → M.IsLB → M'.IsLB → ∀ (U : Y.Opens) (W : Y'.Opens) (O : Z.Opens) (e₁ : O ≤ p₁ ⁻¹ᵁ U) (e₂ : O ≤ p₂ ⁻¹ᵁ W), IsAffineOpen U → IsAffineOpen W → O = p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ W → ∃ E : SecOnR f M U ⊗[R] SecOnR f' M' W ≃ₗ[R] SecOnR (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) O, ∀ (a : SecOn M U) (b : SecOn M' W) (p : (M.pull p₁).ι) (l : (M'.pull p₂).ι), SecOn.twCoord ((SecOnR.of _ _ O).symm (E (SecOnR.of f M U a ⊗ₜ SecOnR.of f' M' W b))) p l = rs Z (inf_le_inf_left O inf_le_left) (GlobalTheory.LB.coord (SecOn.pullLE M p₁ U O e₁ a) p) * rs Z (inf_le_inf_left O inf_le_right) (GlobalTheory.LB.coord (SecOn.pullLE M' p₂ W O e₂ b) l) := by
  intro R _ Y Y' Z f f' p₁ p₂ M M' H hM hM' U W O e₁ e₂ hU hW e
  have hO : IsAffineOpen O := e ▸ isAffineOpen_inf H hU hW
  letI := cstAlgebra f U
  letI := cstAlgebra f' W
  letI := cstAlgebra (p₁ ≫ f) O
  letI : Algebra Γ(Y, U) Γ(Z, O) := (p₁.appLE U O e₁).hom.toAlgebra
  letI : Algebra Γ(Y', W) Γ(Z, O) := (p₂.appLE W O e₂).hom.toAlgebra
  haveI : IsScalarTower R Γ(Y, U) Γ(Z, O) :=
    .of_algebraMap_eq fun r => (appLE_cst (g := RingHom.id R) (by simp) e₁ r).symm
  haveI : IsScalarTower R Γ(Y', W) Γ(Z, O) :=
    .of_algebraMap_eq fun r => (appLE_cst (g := RingHom.id R) (by simp [H.w]) e₂ r).symm
  haveI : Algebra.IsPushout R Γ(Y', W) Γ(Y, U) Γ(Z, O) :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_prod H e₁ e₂ hU hW e)
  letI : Module Γ(Y, U) (SecOn (M.pull p₁) O) := Module.compHom _ (p₁.appLE U O e₁).hom
  haveI : IsScalarTower Γ(Y, U) Γ(Z, O) (SecOn (M.pull p₁) O) :=
    .of_algebraMap_smul fun _ _ => rfl
  letI : Module Γ(Y', W) (SecOn (M'.pull p₂) O) := Module.compHom _ (p₂.appLE W O e₂).hom
  haveI : IsScalarTower Γ(Y', W) Γ(Z, O) (SecOn (M'.pull p₂) O) :=
    .of_algebraMap_smul fun _ _ => rfl
  let j₁ : SecOnR f M U →ₗ[Γ(Y, U)] SecOn (M.pull p₁) O :=
    { toFun := SecOn.pullLE M p₁ U O e₁
      map_add' := (SecOn.pullLE M p₁ U O e₁).map_add
      map_smul' := (SecOn.pullLE M p₁ U O e₁).map_smulₛₗ }
  let j₂ : SecOnR f' M' W →ₗ[Γ(Y', W)] SecOn (M'.pull p₂) O :=
    { toFun := SecOn.pullLE M' p₂ W O e₂
      map_add' := (SecOn.pullLE M' p₂ W O e₂).map_add
      map_smul' := (SecOn.pullLE M' p₂ W O e₂).map_smulₛₗ }
  have h₁ : IsBaseChange Γ(Z, O) j₁ :=
    SecOn.isBaseChange_pullLE hM p₁ hU hO e₁ (fun _ => rfl) j₁ fun _ => rfl
  have h₂ : IsBaseChange Γ(Z, O) j₂ :=
    SecOn.isBaseChange_pullLE hM' p₂ hW hO e₂ (fun _ => rfl) j₂ fun _ => rfl
  obtain ⟨E, hE, hE'⟩ := exists_tensor_addEquiv (R := R) h₁ h₂
  let F := LinearEquiv.ofBijective _
    (secMulHom_bijective (LB.isLB_pull hM p₁) (LB.isLB_pull hM' p₂) hO) ≪≫ₗ
      SecOnR.of (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) O
  refine ⟨{ E.trans F.toAddEquiv with
    map_smul' := fun r z => (congrArg F (hE' r z)).trans (F.map_smul _ _) }, fun a b p l => ?_⟩
  exact congrArg (fun z => SecOn.twCoord (secMulHom _ _ _ z) p l) (hE a b)
end GlobalTheory.AbLaw
