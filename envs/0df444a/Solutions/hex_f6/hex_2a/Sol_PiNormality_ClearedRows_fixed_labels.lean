-- Prove2me | solution 1 for PiNormality.ClearedRows.fixed_labels
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:15:53.455358+00:00
-- url     : https://prove2.me/submissions/eb61d8e2-0fd4-4688-886d-a863af2525ff

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator

open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedRows
theorem solution (s L : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ l k, L < l → f l k = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p.1 p.2) =
      ∑ l ∈ Finset.range (L + 1), if l ≤ s then f l (s - l) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  by_cases h : s ≤ L
  · calc
      _ = ∑ l ∈ Finset.range (s + 1), if l ≤ s then f l (s - l) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        simp [show ¬ l ≤ s by omega]
  · calc
      _ = ∑ l ∈ Finset.range (L + 1), f l (s - l) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        exact hz _ _ (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
