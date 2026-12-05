-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.coefficientInsertion_integers_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:51.404117+00:00
-- url     : https://prove2.me/submissions/6821bbf6-3cdf-4ce0-96e6-7fecf157d947

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.coefficientInsertion_integers_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced

private abbrev Integers := ULift.{1} ℤ

private def leftIntegerTensor (A : Type 1) [AddCommGroup A] :
    Integers ⊗[ℤ] A ≃ₗ[ℤ] A :=
  (TensorProduct.congr
    (AddEquiv.toIntLinearEquiv (AddEquiv.ulift : Integers ≃+ ℤ)) (LinearEquiv.refl ℤ A)).trans
    (TensorProduct.lid ℤ A)

private theorem leftIntegerTensor_tmul (A : Type 1) [AddCommGroup A]
    (z : Integers) (a : A) :
    leftIntegerTensor A (z ⊗ₜ[ℤ] a) = z.down • a := by
  change TensorProduct.lid ℤ A (z.down ⊗ₜ[ℤ] a) = _
  exact TensorProduct.lid_tmul a z.down

private theorem leftIntegerTensor_symm (A : Type 1) [AddCommGroup A] (a : A) :
    (leftIntegerTensor A).symm a = (ULift.up 1 : Integers) ⊗ₜ[ℤ] a := by
  apply (leftIntegerTensor A).injective
  rw [LinearEquiv.apply_symm_apply, leftIntegerTensor_tmul, one_zsmul]

private def integerInsertionPresheaf (X : Scheme.{0}) (n : ℕ) :
    (mu X n).obj ⟶ coefficientPresheaf X n Integers where
  app V := AddCommGrpCat.ofHom ((leftIntegerTensor
    (ToType ((mu X n).obj.obj V))).symm.toAddMonoidHom)
  naturality := by
    intro V W f
    ext x
    change (leftIntegerTensor _).symm ((mu X n).obj.map f x) =
      TensorProduct.map LinearMap.id (((mu X n).obj.map f).hom.toIntLinearMap)
        ((leftIntegerTensor _).symm x)
    rw [leftIntegerTensor_symm, leftIntegerTensor_symm, TensorProduct.map_tmul] <;> rfl

/-- Inserting the generator $1$ identifies $\mu_n$ with $\mathbb Z\otimes\mu_n$ -/
theorem _root_.solution (X : Scheme.{0}) (n : ℕ) :
    IsIso (coefficientInsertion X n (ULift.{1} ℤ) (ULift.up 1)) := by
  let P := coefficientPresheaf X n Integers
  let J := smallEtaleSiteTopology X
  let a := integerInsertionPresheaf X n
  letI : ∀ V : X.Etaleᵒᵖ, IsIso (a.app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (leftIntegerTensor
      (ToType ((mu X n).obj.obj V))).symm.bijective
  have : IsIso a := NatIso.isIso_of_isIso_app a
  have hSheaf : Presheaf.IsSheaf J P := (Presheaf.isSheaf_of_iso_iff (J := J) (asIso a)).mp (mu X n).property
  have : IsIso (toSheafify J P) := isIso_toSheafify J hSheaf
  let forgetSheaf := sheafToPresheaf J Ab.{1}
  have hMap : forgetSheaf.map (coefficientInsertion X n Integers (ULift.up 1)) =
      a ≫ toSheafify J P := by
    ext T x
    change (toSheafify J P).app T (ULift.up 1 ⊗ₜ[ℤ] x) =
      (toSheafify J P).app T ((leftIntegerTensor _).symm x)
    rw [leftIntegerTensor_symm]
  have : IsIso (forgetSheaf.map (coefficientInsertion X n Integers (ULift.up 1))) := by
    rw [hMap]
    exact (asIso a ≪≫ asIso (toSheafify J P)).isIso_hom
  exact isIso_of_reflects_iso _ forgetSheaf

end WeilConjectures.CurveTrace.Nonreduced
end

end
