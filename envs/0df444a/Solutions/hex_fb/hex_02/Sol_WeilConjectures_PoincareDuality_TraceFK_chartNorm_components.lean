-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_components
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:56.01221+00:00
-- url     : https://prove2.me/submissions/c7e0684d-802c-40a8-a735-cf98c5b02432

import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Norm.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_components`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.PoincareDuality.TraceFK

open scoped BigOperators

private theorem chartNorm_prod {A B C : Type*} [Field A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Module.Finite A B] [Module.Finite A C] (x : B × C) :
    Algebra.norm A x = Algebra.norm A x.1 * Algebra.norm A x.2 := by
  simp only [Algebra.norm_apply]
  have h : Algebra.lmul A (B × C) x =
      LinearMap.prodMap (Algebra.lmul A B x.1) (Algebra.lmul A C x.2) := rfl
  rw [h, LinearMap.det_prodMap]

/-- The norm on a finite product of finite algebras is the product of the norms -/
theorem _root_.solution {A : Type*} [Field A] :
    ∀ {ι : Type*} [Fintype ι] (B : ι → Type*) [∀ i, CommRing (B i)]
      [∀ i, Algebra A (B i)] [∀ i, Module.Finite A (B i)] (x : ∀ i, B i),
      Algebra.norm A x = ∏ i, Algebra.norm A (x i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e IH B _ _ _ x
    let _ : Fintype α := .ofEquiv β e.symm
    let f := AlgEquiv.piCongrLeft A B e
    let x' : ∀ i : α, B (e i) := fun i ↦ x (e i)
    have hx : f x' = x := f.apply_symm_apply x
    calc
      Algebra.norm A x = Algebra.norm A (f x') := congrArg (Algebra.norm A) hx.symm
      _ = Algebra.norm A x' := Algebra.norm_eq_of_algEquiv f x'
      _ = ∏ i : α, Algebra.norm A (x (e i)) := IH (fun i ↦ B (e i)) x'
      _ = ∏ i : β, Algebra.norm A (x i) := e.prod_comp (fun i ↦ Algebra.norm A (x i))
  · intro B _ _ _ x
    rw [Subsingleton.elim x 1, map_one]
    simp
  · intro ι _ IH B _ _ _ x
    let f : (∀ i, B i) ≃ₐ[A] B none × (∀ i : ι, B (some i)) :=
      { RingEquiv.piOptionEquivProd with commutes' := fun _ ↦ rfl }
    calc
      Algebra.norm A x = Algebra.norm A (f x) := (Algebra.norm_eq_of_algEquiv f x).symm
      _ = Algebra.norm A (x none) * Algebra.norm A (fun i : ι ↦ x (some i)) :=
        chartNorm_prod (f x)
      _ = ∏ i : Option ι, Algebra.norm A (x i) := by
        rw [IH (fun i : ι ↦ B (some i)), Fintype.prod_option]

end WeilConjectures.PoincareDuality.TraceFK
end

end
