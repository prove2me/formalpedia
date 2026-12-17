-- Prove2me | solution 1 for GlobalTheory.ThetaIsoGood.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:41:00.495792+00:00
-- url     : https://prove2.me/submissions/73dfac6c-a702-4edb-a06e-4488fef337c7

import Mathlib
set_option maxHeartbeats 400000

theorem solution {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ U) (j : V →ₗ[ℂ] W) (hj : Function.Injective j) (f : U → W) (hI : ∀ x ∈ S, f x ∈ LinearMap.range j)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, f (x + y) = f x + f y) (hsm : ∀ c : ℂ, ∀ x ∈ S, f (c • x) = c • f x) :
    ∃ p : U →ₗ[ℂ] V, ∀ x ∈ S, j (p x) = f x := by
  let fS : S →ₗ[ℂ] W :=
    { toFun := fun x => f x
      map_add' := fun x y => hadd x x.2 y y.2
      map_smul' := fun c x => hsm c x x.2 }
  have hr : ∀ x : S, fS x ∈ LinearMap.range j := fun x => hI x x.2
  let g0 : S →ₗ[ℂ] LinearMap.range j := fS.codRestrict (LinearMap.range j) hr
  let e : V ≃ₗ[ℂ] LinearMap.range j := LinearEquiv.ofInjective j hj
  let g : S →ₗ[ℂ] V := e.symm.toLinearMap ∘ₗ g0
  obtain ⟨p, hp⟩ := LinearMap.exists_extend g
  refine ⟨p, fun x hx => ?_⟩
  have h1 : p x = g ⟨x, hx⟩ := by
    have := LinearMap.congr_fun hp ⟨x, hx⟩
    simpa using this
  have h2 : e (g ⟨x, hx⟩) = g0 ⟨x, hx⟩ := by
    simp [g]
  have h3 : j (g ⟨x, hx⟩) = f x := by
    have := congrArg Subtype.val h2
    simpa [e, g0, fS] using this
  rw [h1]; exact h3
