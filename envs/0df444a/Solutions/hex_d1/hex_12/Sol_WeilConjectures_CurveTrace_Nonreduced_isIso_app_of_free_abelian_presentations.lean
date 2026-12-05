-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.isIso_app_of_free_abelian_presentations
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:34.063932+00:00
-- url     : https://prove2.me/submissions/d9b178db-8305-4903-ac5c-29003d29feb8

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.isIso_app_of_free_abelian_presentations`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Nonreduced

universe u

local notation "Z" => (AddCommGrpCat.of (ULift ℤ))

private def integerSum (I : Type u) : Cofan (fun _ : I => Z) :=
  Cofan.mk (AddCommGrpCat.free.obj I) fun i => AddCommGrpCat.ofHom
    ((zmultiplesHom _ (FreeAbelianGroup.of i)).comp AddEquiv.ulift.toAddMonoidHom)

private def integerSum_isColimit (I : Type u) : IsColimit (integerSum I) := by
  refine Cofan.IsColimit.mk _ (fun s => AddCommGrpCat.ofHom
    (FreeAbelianGroup.lift (fun i => s.inj i (ULift.up 1)))) ?_ ?_
  · intro s i
    ext x
    obtain ⟨x⟩ := x
    change FreeAbelianGroup.lift (fun k => s.inj k (ULift.up 1))
      (x • FreeAbelianGroup.of i) = s.inj i (ULift.up x)
    rw [map_zsmul, FreeAbelianGroup.lift_apply_of, ← (s.inj i).hom.map_zsmul]
    congr 1
    apply ULift.down_injective
    exact mul_one _
  · intro s m hm
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro i
    have h := ConcreteCategory.congr_hom (hm i) (ULift.up 1)
    change m ((1 : ℤ) • FreeAbelianGroup.of i) = s.inj i (ULift.up 1) at h
    rw [one_zsmul] at h
    exact h.trans (FreeAbelianGroup.lift_apply_of _ _).symm

private def freeCover (A : AddCommGrpCat.{u}) : AddCommGrpCat.free.obj (ToType A) ⟶ A :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift id)

private instance freeCover_epi (A : AddCommGrpCat.{u}) : Epi (freeCover A) :=
  (AddCommGrpCat.epi_iff_surjective _).2 fun a =>
    ⟨FreeAbelianGroup.of a, FreeAbelianGroup.lift_apply_of _ _⟩

/-- A natural transformation of functors on abelian groups is an isomorphism if it is so on $\mathbb Z$ and both functors preserve sums and cokernels -/
theorem _root_.solution
    {D : Type*} [Category* D] {L H : AddCommGrpCat.{u} ⥤ D} (τ : L ⟶ H)
    [IsIso (τ.app Z)]
    (lSum : ∀ I : Type u, PreservesColimit (Discrete.functor (fun _ : I => Z)) L)
    (hSum : ∀ I : Type u, PreservesColimit (Discrete.functor (fun _ : I => Z)) H)
    (lCoker : ∀ {I J : Type u} (f : AddCommGrpCat.free.obj I ⟶ AddCommGrpCat.free.obj J),
      PreservesColimit (parallelPair f 0) L)
    (hCoker : ∀ {I J : Type u} (f : AddCommGrpCat.free.obj I ⟶ AddCommGrpCat.free.obj J),
      PreservesColimit (parallelPair f 0) H)
    (A : AddCommGrpCat.{u}) : IsIso (τ.app A) := by
  have hFree (I : Type u) : IsIso (τ.app (AddCommGrpCat.free.obj I)) := by
    let K := Discrete.functor (fun _ : I => Z)
    letI : ∀ w, IsIso ((Functor.whiskerLeft K τ).app w) :=
      fun _ => inferInstanceAs (IsIso (τ.app Z))
    have : IsIso (Functor.whiskerLeft K τ) := NatIso.isIso_of_isIso_app _
    have := lSum I
    have := hSum I
    exact isIso_app_coconePt_of_preservesColimit K τ _ (integerSum_isColimit I)
  let q := freeCover A
  let p := freeCover (kernel q)
  let f := p ≫ kernel.ι q
  have hzero : f ≫ q = 0 := by
    rw [Category.assoc, kernel.condition, comp_zero]
  have hC : IsColimit (CokernelCofork.ofπ q (kernel.condition q)) := by
    have h : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q)
    have : Epi q := freeCover_epi A
    exact h.gIsCokernel
  have hF : IsColimit (CokernelCofork.ofπ q hzero) :=
    CokernelCofork.isColimitOfIsColimitOfIff' hC f (fun {_} φ => by
      have : Epi p := freeCover_epi (kernel q)
      change kernel.ι q ≫ φ = 0 ↔ (p ≫ kernel.ι q) ≫ φ = 0
      rw [Category.assoc, ← cancel_epi p, comp_zero])
  have := lCoker f
  have := hCoker f
  let K := parallelPair f 0
  letI : ∀ w, IsIso ((Functor.whiskerLeft K τ).app w) := by
    intro w
    cases w
    · exact hFree (ToType (kernel q))
    · exact hFree (ToType A)
  have : IsIso (Functor.whiskerLeft K τ) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K τ _ hF

end WeilConjectures.CurveTrace.Nonreduced
end

end
