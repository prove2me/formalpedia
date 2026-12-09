-- Prove2me | solution 1 for GlobalTheory.KCoinvGood.factor_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:24.228307+00:00
-- url     : https://prove2.me/submissions/9b0ff2ee-505e-4e6c-a660-9af132207fa3

import Mathlib
set_option autoImplicit false

theorem solution {V P : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    (S : Submodule ℂ V) (p : V →ₗ[ℂ] P) (l : V →ₗ[ℂ] ℂ) (honto : S.map p = ⊤) (hk : ∀ φ ∈ S, p φ = 0 → l φ = 0) :
    ∃ l₀ : P →ₗ[ℂ] ℂ, ∀ φ ∈ S, l φ = l₀ (p φ) := by
  have hrange : LinearMap.range (p.comp S.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, honto]
  have hker : LinearMap.ker (p.comp S.subtype) ≤ LinearMap.ker (l.comp S.subtype) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hx ⊢
    exact hk x x.2 hx
  let e := (p.comp S.subtype).quotKerEquivOfSurjective (LinearMap.range_eq_top.mp hrange)
  let q := (LinearMap.ker (p.comp S.subtype)).liftQ (l.comp S.subtype) hker
  refine ⟨q.comp e.symm.toLinearMap, fun φ hφ => ?_⟩
  have : e.symm (p φ) = Submodule.Quotient.mk ⟨φ, hφ⟩ := by
    apply e.injective
    simp [e]
  simp [q, this]
