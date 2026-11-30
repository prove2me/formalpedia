-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharMul.tensor_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:52.812397+00:00
-- url     : https://prove2.me/submissions/a6064fc5-2407-4ec1-86d3-48791b86fc5d

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharMul
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.CompanionTheory.Ar.BT.CharMul
theorem _root_.solution {K B₁ B₂ I J : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B₁] [CommRing B₂] [Algebra R B₁] [Algebra R B₂] [Module.Flat R B₁]
    [Finite I] [Finite J] (e : I → B₁ →ₐ[R] K) (f : J → B₂ →ₐ[R] K)
    (he : ∀ b, (∀ i, e i b = 0) → b = 0) (hf : ∀ b, (∀ j, f j b = 0) → b = 0)
    (x : B₁ ⊗[R] B₂) (h : ∀ i j, Algebra.TensorProduct.productMap (e i) (f j) x = 0) : x = 0 := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  haveI : Module.Flat R (J → K) := Module.Flat.trans R K (J → K)
  let E : B₁ →ₗ[R] (I → K) := LinearMap.pi fun i => (e i).toLinearMap
  let F : B₂ →ₗ[R] (J → K) := LinearMap.pi fun j => (f j).toLinearMap
  have hE : Function.Injective E :=
    (injective_iff_map_eq_zero E).2 fun b hb => he b fun i => congrFun hb i
  have hF : Function.Injective F :=
    (injective_iff_map_eq_zero F).2 fun b hb => hf b fun j => congrFun hb j
  have inj1 := Module.Flat.lTensor_preserves_injective_linearMap (M := B₁) F hF
  have inj2 := Module.Flat.rTensor_preserves_injective_linearMap (M := J → K) E hE
  let y : (I → K) ⊗[R] (J → K) := LinearMap.rTensor (J → K) E (LinearMap.lTensor B₁ F x)
  have key0 : ∀ i j (x : B₁ ⊗[R] B₂), TensorProduct.lift (LinearMap.mul R K)
      (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
        (LinearMap.rTensor (J → K) E (LinearMap.lTensor B₁ F x))) =
      Algebra.TensorProduct.productMap (e i) (f j) x := by
    intro i j x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, F]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) y = (0 : K ⊗[R] K) := by
    intro i j
    apply Algebra.IsEpi.injective_lift_mul (R := R) (A := K)
    rw [map_zero, ← h i j]
    exact key0 i j x
  have key1 : ∀ i j (y : (I → K) ⊗[R] (J → K)),
      TensorProduct.piRight R R K (fun _ : J => K) (TensorProduct.piLeft R (J → K) (fun _ : I => K) y i) j =
      TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) y := by
    intro i j y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  have y0 : y = 0 := by
    apply (TensorProduct.piLeft R (J → K) (fun _ : I => K)).injective
    rw [map_zero]
    funext i
    apply (TensorProduct.piRight R R K (fun _ : J => K)).injective
    rw [Pi.zero_apply, map_zero]
    funext j
    rw [Pi.zero_apply, ← key i j]
    exact key1 i j y
  exact inj1 (inj2 (by simpa [y] using y0))
end GlobalTheory.CompanionTheory.Ar.BT.CharMul
