-- Prove2me | solution 1 for AlgebraicGeometry.Etale.sections_eq_of_surjective_precomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:18.141048+00:00
-- url     : https://prove2.me/submissions/69d58fd3-98db-4ba4-961f-48ca068f82f7

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Etale.sections_eq_of_surjective_precomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

/-- Sections of an étale morphism agreeing after a surjection are equal -/
theorem _root_.solution
    {S0 S X : AlgebraicGeometry.Scheme.{u}} (i : S0 ⟶ S)
    [AlgebraicGeometry.Surjective i] (f : X ⟶ S) [AlgebraicGeometry.Etale f]
    (sigma tau : S ⟶ X) (hsigma : sigma ≫ f = 𝟙 S)
    (htau : tau ≫ f = 𝟙 S) (heq : i ≫ sigma = i ≫ tau) :
    sigma = tau := by
  let pair : S ⟶ pullback f f :=
    pullback.lift sigma tau (hsigma.trans htau.symm)
  have hpair : i ≫ pair = i ≫ sigma ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pair, pullback.lift_fst,
        pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, pair, pullback.lift_snd,
        pullback.diagonal_snd, Category.comp_id]
      exact heq.symm
  have hrange : Set.range pair ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := i.surjective s
    refine ⟨sigma (i t), ?_⟩
    have hpoint := congrArg (fun k : S0 ⟶ pullback f f => k t) hpair
    simp only [AlgebraicGeometry.Scheme.Hom.comp_apply] at hpoint
    rw [← ht]
    exact hpoint.symm
  let c : S ⟶ X :=
    AlgebraicGeometry.IsOpenImmersion.lift (pullback.diagonal f) pair hrange
  have hfac : c ≫ pullback.diagonal f = pair :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac (pullback.diagonal f) pair hrange
  have hcsigma : c = sigma := by
    calc
      c = (c ≫ pullback.diagonal f) ≫ pullback.fst f f := by
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      _ = pair ≫ pullback.fst f f := by rw [hfac]
      _ = sigma := pullback.lift_fst _ _ _
  have hctau : c = tau := by
    calc
      c = (c ≫ pullback.diagonal f) ≫ pullback.snd f f := by
        simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      _ = pair ≫ pullback.snd f f := by rw [hfac]
      _ = tau := pullback.lift_snd _ _ _
  exact hcsigma.symm.trans hctau
end

end
