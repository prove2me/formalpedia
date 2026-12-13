-- Prove2me | solution 1 for GlobalTheory.AbelianHodge.exists_isCompl_ker
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:37:00.028209+00:00
-- url     : https://prove2.me/submissions/caea35c8-875d-49a1-a4d1-34b41834968d

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ C : Submodule R M, IsCompl (LinearMap.ker f) C := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hinj : Function.Injective s := fun a b hab => by
    have := congrArg f hab
    simpa [← LinearMap.comp_apply, hs] using this
  let g : M →ₗ[R] LinearMap.range s := (LinearMap.rangeRestrict s) ∘ₗ f
  have hg : ∀ x : LinearMap.range s, g x = x := by
    rintro ⟨_, n, rfl⟩
    apply Subtype.ext
    simp [g, ← LinearMap.comp_apply, hs]
  have hker : LinearMap.ker g = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker, g, LinearMap.comp_apply]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simp at this
      exact hinj (by simpa using this)
    · intro h; simp [h]
  refine ⟨LinearMap.range s, ?_⟩
  have := LinearMap.isCompl_of_proj hg
  rw [hker] at this
  exact this.symm
