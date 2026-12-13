-- Prove2me | solution 1 for GlobalTheory.KSplitIdent.exists_rep_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:43:50.319902+00:00
-- url     : https://prove2.me/submissions/13c2c7b3-0542-42ed-b437-c06411cc8489

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {G S P : Type} [Group G] [AddCommGroup S] [Module ℂ S] [AddCommGroup P] [Module ℂ P] (ρ : Representation ℂ G S) (q : S →ₗ[ℂ] P) (hq : Function.Surjective q) (hk : ∀ g x, q x = 0 → q (ρ g x) = 0) : ∃ τ : Representation ℂ G P, ∀ g x, τ g (q x) = q (ρ g x) := by
  have key : ∀ g, ∃ f : P →ₗ[ℂ] P, ∀ x, f (q x) = q (ρ g x) := by
    intro g
    have hle : LinearMap.ker q ≤ LinearMap.ker (q ∘ₗ ρ g) := by
      intro x hx
      exact hk g x hx
    refine ⟨(Submodule.liftQ (LinearMap.ker q) (q ∘ₗ ρ g) hle).comp
      (LinearMap.quotKerEquivOfSurjective q hq).symm.toLinearMap, ?_⟩
    intro x
    have : (LinearMap.quotKerEquivOfSurjective q hq).symm (q x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [this]
  choose f hf using key
  have uniq : ∀ (u v : P →ₗ[ℂ] P), (∀ x, u (q x) = v (q x)) → u = v := by
    intro u v h
    ext p
    obtain ⟨x, rfl⟩ := hq p
    exact h x
  refine ⟨MonoidHom.mk ⟨f, ?_⟩ ?_, fun g x => hf g x⟩
  · apply uniq
    intro x
    rw [hf]; simp
  · intro g h
    apply uniq
    intro x
    simp [hf]
