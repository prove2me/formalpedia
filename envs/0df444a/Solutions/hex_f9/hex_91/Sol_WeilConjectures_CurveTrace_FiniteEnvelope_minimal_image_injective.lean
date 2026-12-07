-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteEnvelope.minimal_image_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:06.233538+00:00
-- url     : https://prove2.me/submissions/c988cd83-8c24-4d25-849b-0e0d6423b64a

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_bc.hex_02.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelope

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.FiniteEnvelope.minimal_image_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteEnvelope

variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

/-- Endomorphisms fixing $S$ are injective on a minimal image -/
theorem _root_.solution (f : E →ₗ[R] E)
    (hf : MinimalFor (fixes i) (fun t => Nat.card t.range) f)
    (t : E →ₗ[R] E) (ht : fixes i t) :
    Function.Injective (fun x : f.range => t x.val) := by
  let v : f.range → (t.comp f).range := fun x =>
    ⟨t x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y, by simpa using congrArg t hy⟩⟩
  have hv : Function.Surjective v := by
    rintro ⟨x, y, rfl⟩
    exact ⟨⟨f y, ⟨y, rfl⟩⟩, rfl⟩
  have hfix : fixes i (t.comp f) := by
    change (t.comp f).comp i = i
    rw [LinearMap.comp_assoc, hf.prop, ht]
  have hcard : Nat.card f.range ≤ Nat.card (t.comp f).range :=
    hf.le_of_le hfix (Nat.card_le_card_of_surjective v hv)
  have hv' := (hv.bijective_of_nat_card_le hcard).injective
  intro x y hxy
  exact hv' (Subtype.ext hxy)

end WeilConjectures.CurveTrace.FiniteEnvelope
end

end
