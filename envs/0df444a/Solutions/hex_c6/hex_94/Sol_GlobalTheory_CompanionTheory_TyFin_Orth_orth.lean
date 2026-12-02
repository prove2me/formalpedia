-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Orth.orth
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:03:51.457595+00:00
-- url     : https://prove2.me/submissions/bff05a9d-9a11-40d1-afb3-38e0a4656695

import Mathlib

open scoped BigOperators

theorem solution : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) (ψ₀ : AddChar K ℂ),
    ψ₀ ≠ 1 → ∀ x : Fin j → K,
    (∑ r : Fin j → K, (ψ₀ (∑ i, r i * x i))⁻¹) = if x = 0 then (Fintype.card K : ℂ) ^ j else 0 := by
  intro K _ _ _ j ψ hψ x
  classical
  by_cases hx : x = 0
  · subst x
    simp
  rw [if_neg hx]
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let L : (Fin j → K) →+ K :=
    { toFun := fun r => ∑ i, r i * x i
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib] }
  have hs : Function.Surjective L := by
    intro z
    refine ⟨fun i => if k = i then z / x k else 0, ?_⟩
    change (∑ i, (if k = i then z / x k else 0) * x i) = z
    simp [ite_mul, hk]
  let χ := ψ.compAddMonoidHom L
  have hχ : χ ≠ 1 := by
    intro h
    apply hψ
    apply AddChar.eq_one_iff.mpr
    intro z
    obtain ⟨r, rfl⟩ := hs z
    exact AddChar.eq_one_iff.mp h r
  calc
    _ = ∑ r : Fin j → K, χ⁻¹ r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [AddChar.inv_apply']
      rfl
    _ = 0 := AddChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ)
