-- Prove2me | solution 1 for ShallowSym.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:03:10.288294+00:00
-- url     : https://prove2.me/submissions/766d6f61-9bfe-42d1-bdb3-7abad5cc0483

import Mathlib
import Definitions.hex_93.hex_ed.Def_ShallowSym_IsSymmetric

open ShallowSym

theorem solution (n : ℕ) (f : Cube n → Bool) (hf : IsSymmetric f) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (n + 1) ∧ ∀ x, f x = decide (weight x ∈ S) := by
  classical
  refine ⟨(Finset.range (n + 1)).filter (fun t => ∃ x : Cube n, weight x = t ∧ f x = true),
    Finset.filter_subset _ _, fun x => ?_⟩
  have hw : weight x < n + 1 := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i => x i = true))
    simp only [Fintype.card_fin] at this
    unfold weight; omega
  by_cases hfx : f x = true
  · rw [hfx]; symm
    simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    exact ⟨hw, x, rfl, hfx⟩
  · rw [Bool.not_eq_true] at hfx
    rw [hfx]; symm
    simp only [decide_eq_false_iff_not, Finset.mem_filter, Finset.mem_range, not_and]
    rintro - ⟨y, hy, hfy⟩
    rw [hf x y hy.symm, hfy] at hfx
    exact Bool.noConfusion hfx
