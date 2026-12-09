-- Prove2me | solution 1 for Cao2026.lemma32_roots
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:06:47.463946+00:00
-- url     : https://prove2.me/submissions/3107c47f-b281-4254-9777-abb498186d28

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution : ∃ l2 l3 l4 l5 : ℝ,
    l2 ∈ Set.Ioo (70 / 100) (71 / 100) ∧ l3 ∈ Set.Ioo (-42 / 100) (-41 / 100) ∧
    l4 ∈ Set.Ioo (-60 / 100) (-59 / 100) ∧ l5 ∈ Set.Ioo (-70 / 100) (-69 / 100) ∧
    Q5.eval l2 = 0 ∧ Q5.eval l3 = 0 ∧ Q5.eval l4 = 0 ∧ Q5.eval l5 = 0 := by
  have hc : Continuous fun x => Q5.eval x := Q5.continuous
  have ev : ∀ x : ℝ, Q5.eval x = 65536 * x ^ 4 + 65536 * x ^ 3 - 16640 * x ^ 2 - 32704 * x - 7973 := by
    intro x; simp [Q5]
  have up : ∀ a b : ℝ, a ≤ b → Q5.eval a < 0 → 0 < Q5.eval b → ∃ l ∈ Set.Ioo a b, Q5.eval l = 0 := by
    intro a b hab ha hb
    obtain ⟨l, hl, h⟩ := intermediate_value_Ioo hab hc.continuousOn ⟨ha, hb⟩
    exact ⟨l, hl, h⟩
  have dn : ∀ a b : ℝ, a ≤ b → 0 < Q5.eval a → Q5.eval b < 0 → ∃ l ∈ Set.Ioo a b, Q5.eval l = 0 := by
    intro a b hab ha hb
    obtain ⟨l, hl, h⟩ := intermediate_value_Ioo' hab hc.continuousOn ⟨hb, ha⟩
    exact ⟨l, hl, h⟩
  obtain ⟨l2, h2, e2⟩ := up (70/100) (71/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
  obtain ⟨l3, h3, e3⟩ := dn (-42/100) (-41/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
  obtain ⟨l4, h4, e4⟩ := up (-60/100) (-59/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
  obtain ⟨l5, h5, e5⟩ := dn (-70/100) (-69/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
  exact ⟨l2, l3, l4, l5, h2, h3, h4, h5, e2, e3, e4, e5⟩


