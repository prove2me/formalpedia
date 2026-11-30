-- Prove2me | solution 1 for GlobalTheory.Et.Small.ext_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:23.339764+00:00
-- url     : https://prove2.me/submissions/6526e158-2169-4b72-b962-d439704e292f

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
attribute [local simp] Ext.mapExactFunctor_comp Ext.mapExactFunctor_mk₀ Ext.mapExactFunctor_extClass
attribute [local instance] Ext.subsingleton_of_injective
namespace GlobalTheory.Et.Small
theorem _root_.solution {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w'} B]
    (Φ : A ⥤ B) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] [Φ.PreservesInjectiveObjects]
    {Z : A} {Z' : B} (a : Z' ⟶ Φ.obj Z) (ha : ∀ F : A, Function.Bijective fun g : Z ⟶ F => a ≫ Φ.map g)
    (n : ℕ) (F : A) :
    Function.Bijective (((Ext.mk₀ a).precomp (Φ.obj F) (zero_add n)).comp (Φ.mapExtAddHom.{w, w'} Z F n)) := by
  induction n generalizing F with
  | zero =>
    rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective Z F)]
    convert (Ext.mk₀_bijective Z' (Φ.obj F)).comp (ha F) using 1
    ext g
    simp
  | succ n hn =>
    let I : InjectivePresentation F := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have : Injective (S.map Φ).X₂ := Functor.PreservesInjectiveObjects.injective_obj I.injective
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (((Ext.mk₀ a).precomp (Φ.obj S.X₂) (zero_add n)).comp (Φ.mapExtAddHom.{w, w'} Z S.X₂ n))
      (((Ext.mk₀ a).precomp (Φ.obj S.X₃) (zero_add n)).comp (Φ.mapExtAddHom.{w, w'} Z S.X₃ n))
      (((Ext.mk₀ a).precomp (Φ.obj S.X₁) (zero_add (n + 1))).comp (Φ.mapExtAddHom.{w, w'} Z S.X₁ (n + 1)))
      (by
        ext x
        change ((Ext.mk₀ a).comp (x.mapExactFunctor Φ) (zero_add n)).comp (Ext.mk₀ (Φ.map S.g)) (add_zero n) =
          (Ext.mk₀ a).comp ((x.comp (Ext.mk₀ S.g) (add_zero n)).mapExactFunctor Φ) (zero_add n)
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero])
      (by
        ext x
        change ((Ext.mk₀ a).comp (x.mapExactFunctor Φ) (zero_add n)).comp (hS.map Φ).extClass rfl =
          (Ext.mk₀ a).comp ((x.comp hS.extClass rfl).mapExactFunctor Φ) (zero_add (n + 1))
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
        exact Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' Z hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' Z' (hS.map Φ) n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ (hS.map Φ) y₁ (by subsingleton) rfl)
end GlobalTheory.Et.Small
