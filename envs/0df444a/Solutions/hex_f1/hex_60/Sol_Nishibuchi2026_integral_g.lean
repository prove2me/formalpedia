-- Prove2me | solution 1 for Nishibuchi2026.integral_g
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:18:38.453696+00:00
-- url     : https://prove2.me/submissions/8eabee8e-df3a-4e29-b6dc-8a95997b1071

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

theorem lin_integral (a b c d : ℝ) :
    ∫ x in a..b, (c * x + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem piece {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f x = c * x + d) :
    ∫ x in a..b, f x = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [← lin_integral]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hab] at hx
  exact h x hx.1 hx.2

theorem g_piece0 : ∫ x in (0 : ℝ)..(5 / 4 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (0 : ℝ) := by
  rw [piece (c := (0 : ℝ)) (d := (0 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem g_piece1 : ∫ x in (5 / 4 : ℝ)..(5 / 3 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (5 / 72 : ℝ) := by
  rw [piece (c := (4 / 5 : ℝ)) (d := (-1 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (4 / 5 : ℝ) * x + (-1 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem g_piece2 : ∫ x in (5 / 3 : ℝ)..(2 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (17 / 90 : ℝ) := by
  rw [piece (c := (7 / 5 : ℝ)) (d := (-2 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (4 / 5 : ℝ) * x + (-1 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (3 / 5 : ℝ) * x + (-1 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem g_piece3 : ∫ x in (2 : ℝ)..(10 / 3 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (64 / 45 : ℝ) := by
  rw [piece (c := (2 / 5 : ℝ)) (d := (0 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (2 / 15 : ℝ) * x + (1 / 3 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (4 / 15 : ℝ) * x + (-1 / 3 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem g_piece4 : ∫ x in (10 / 3 : ℝ)..(15 / 2 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (275 / 72 : ℝ) := by
  rw [piece (c := (-1 / 5 : ℝ)) (d := (2 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (-1 / 15 : ℝ) * x + (1 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (-2 / 15 : ℝ) * x + (1 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem g_piece5 : ∫ x in (15 / 2 : ℝ)..(15 : ℝ), (g1 (2 / 3) x + g2 (2 / 3) x) = (15 / 8 : ℝ) := by
  rw [piece (c := (-1 / 15 : ℝ)) (d := (1 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eG1 : g1 (2 / 3) x = (-1 / 15 : ℝ) * x + (1 : ℝ) := by
        simp only [g1, min_def, max_def]; split_ifs <;> linarith
      have eG2 : g2 (2 / 3) x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [g2, min_def, max_def]; split_ifs <;> linarith
      rw [eG1, eG2]
      ring)]
  norm_num

theorem integral_g_raw : ∫ x in (0 : ℝ)..15, (g1 (2 / 3) x + g2 (2 / 3) x) = 59 / 8 := by
  have hc : Continuous (fun x : ℝ => g1 (2 / 3) x + g2 (2 / 3) x) := by unfold g1 g2; fun_prop
  rw [← integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (5 / 4 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (5 / 4 : ℝ)) (b := (5 / 3 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (5 / 3 : ℝ)) (b := (2 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (2 : ℝ)) (b := (10 / 3 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (10 / 3 : ℝ)) (b := (15 / 2 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [g_piece0, g_piece1, g_piece2, g_piece3, g_piece4, g_piece5]
  norm_num

theorem integral_g_arch :
    1 / 2 * ∫ x in (0 : ℝ)..15, (g1 (2 / 3) x + g2 (2 / 3) x) = 59 / 16 := by
  rw [integral_g_raw]; norm_num

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution :
    1 / 2 * ∫ x in (0 : ℝ)..15, (g1 (2 / 3) x + g2 (2 / 3) x) = 59 / 16 := by
  apply Nishibuchi2026.integral_g_arch <;> assumption
