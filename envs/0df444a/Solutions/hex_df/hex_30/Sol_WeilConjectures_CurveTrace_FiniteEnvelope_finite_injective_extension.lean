-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteEnvelope.finite_injective_extension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:07.086006+00:00
-- url     : https://prove2.me/submissions/ecb3b825-fcc1-4dea-9d96-53a93a05142f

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
import Definitions.hex_85.hex_fe.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelopeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.FiniteEnvelope.finite_injective_extension`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteEnvelope

variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

/-- A finite injective module contains an injective hull of a submodule -/
theorem _root_.solution [Module.Injective R E] (hi : Function.Injective i)
    {I : Type*} [AddCommGroup I] [Module R I] [Module.Injective R I]
    (j : S →ₗ[R] I) (hj : Function.Injective j) :
    ∃ (T : Submodule R E) (_ : Module.Injective R T)
      (g : T →ₗ[R] I), Function.Injective g ∧
        ∃ a : S →ₗ[R] T, g.comp a = j := by
  obtain ⟨f, hf⟩ := exists_minimalFor_of_wellFoundedLT (fixes i)
    (fun t : E →ₗ[R] E => Nat.card t.range) ⟨LinearMap.id, by simp [fixes]⟩
  obtain ⟨r, hr⟩ := minimal_image_retract i f hf
  have hT : Module.Injective R f.range := injective_of_retract f.range r hr
  obtain ⟨g, hg⟩ := Module.Injective.extension_property R I S E i hi j
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R E S I j hj i
  have ht : fixes i (h.comp g) := by
    change (h.comp g).comp i = i
    rw [LinearMap.comp_assoc, hg, hh]
  let a : S →ₗ[R] f.range := i.codRestrict _ (fun x => ⟨i x, by
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hf.prop x⟩)
  refine ⟨f.range, hT, g.comp f.range.subtype, ?_, a, ?_⟩
  · intro x y hxy
    apply minimal_image_injective i f hf (h.comp g) ht
    exact congrArg h hxy
  · exact hg

end WeilConjectures.CurveTrace.FiniteEnvelope
end

end
