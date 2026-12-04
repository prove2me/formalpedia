-- Prove2me | solution 1 for GlobalTheory.AbLaw.ExtProd.exists_tensor_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:25.351744+00:00
-- url     : https://prove2.me/submissions/9639af23-648a-4d6f-a3c7-4e3255928799

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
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



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd
namespace GlobalTheory.AbLaw.ExtProd
theorem _root_.solution {R A B C P Q N N' : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R B A C]
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommGroup Q] [Module R Q] [Module B Q] [IsScalarTower R B Q]
    [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    [AddCommGroup N'] [Module B N'] [Module C N'] [IsScalarTower B C N']
    {j : P →ₗ[A] N} {j' : Q →ₗ[B] N'} (hj : IsBaseChange C j) (hj' : IsBaseChange C j') :
    ∃ E : P ⊗[R] Q ≃+ N ⊗[C] N', (∀ x y, E (x ⊗ₜ y) = j x ⊗ₜ j' y) ∧
      ∀ (r : R) z, E (r • z) = algebraMap R C r • E z := by
  let E₁ : P ⊗[R] Q ≃ₗ[R] Q ⊗[R] P := TensorProduct.comm R P Q
  let E₂ : Q ⊗[R] P ≃ₗ[B] Q ⊗[B] (B ⊗[R] P) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B Q P).symm
  let E₃ : Q ⊗[B] (B ⊗[R] P) ≃ₗ[B] (C ⊗[A] P) ⊗[B] Q :=
    TensorProduct.comm B _ _ ≪≫ₗ
      (Algebra.IsPushout.cancelBaseChange R B A C P).symm.rTensor Q
  let E₄ : (C ⊗[A] P) ⊗[B] Q ≃ₗ[C] (C ⊗[A] P) ⊗[C] (C ⊗[B] Q) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B C C (C ⊗[A] P) Q).symm
  let E₅ : (C ⊗[A] P) ⊗[C] (C ⊗[B] Q) ≃ₗ[C] N ⊗[C] N' := TensorProduct.congr hj.equiv hj'.equiv
  let E : P ⊗[R] Q ≃+ N ⊗[C] N' :=
    (((E₁.toAddEquiv.trans E₂.toAddEquiv).trans E₃.toAddEquiv).trans E₄.toAddEquiv).trans
      E₅.toAddEquiv
  have hE (x : P) (y : Q) : E (x ⊗ₜ y) = j x ⊗ₜ j' y := by
    change E₅ (E₄ (E₃ (E₂ (E₁ (x ⊗ₜ y))))) = _
    simp [E₁, E₂, E₃, E₄, E₅]
  refine ⟨E, hE, fun r z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.smul_tmul', hE, hE, TensorProduct.smul_tmul', ← algebraMap_smul A r x,
      j.map_smul (algebraMap R A r) x, IsScalarTower.algebraMap_apply R A C, algebraMap_smul C]
end GlobalTheory.AbLaw.ExtProd
