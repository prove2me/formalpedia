-- Prove2me | solution 1 for Mata2024.Bridges.positiveLeftApproximationSequence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:05:38.471908+00:00
-- url     : https://prove2.me/submissions/bc37fc8b-2ed5-418c-8d2a-4f0b36be8cbe

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ (∀ n, b n < a) ∧ Monotone b ∧
      Tendsto b atTop (𝓝 a) := by
  refine ⟨fun n => a - a / (n + 2), ?_, ?_, ?_, ?_⟩
  · intro n
    have : a / (n + 2) ≤ a := div_le_self ha.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    simp only; linarith
  · intro n
    have : 0 < a / (n + 2) := div_pos ha (by positivity)
    simp only; linarith
  · intro m n hmn
    have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have : a / (n + 2) ≤ a / (m + 2) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    simp only; linarith
  · have h0 : Tendsto (fun n : ℕ => ((n:ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => a / ((n:ℝ) + 2)) atTop (𝓝 0) :=
      h0.const_div_atTop a
    simpa using (tendsto_const_nhds (x := a)).sub h1
