-- Prove2me | solution 1 for ElliottHalberstam.one_le_re_LSeries_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:44.288759+00:00
-- url     : https://prove2.me/submissions/0815c204-8d87-48fc-91a4-11b0352a49db

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_09.hex_6d.Thm_ElliottHalberstam_re_LSeries_logMul_two

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (a : ArithmeticFunction ℂ) (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) : 1 ≤ (LSeries ↗a 2).re := by
  set a' : ℕ → ℝ := fun n ↦ (a n).re with ha'
  have hcoe : (fun n ↦ ((a' n : ℝ) : ℂ)) = ↗a := by
    funext n
    refine Complex.ext (by simp [ha']) ?_
    have := (Complex.nonneg_iff.mp (ha n)).2
    simp [ha', ← this]
  have ha'0 : ∀ n, 0 ≤ a' n := fun n ↦ (Complex.nonneg_iff.mp (ha n)).1
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ ((a' n : ℝ) : ℂ)) ≤ 1 := by
    rw [hcoe]
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦
      hsum y (by simpa using (by exact_mod_cast hy : (1 : ℝ) < y))
  have h := (re_LSeries_logMul_two ha'0 habs 0).2 rfl
  rw [Function.iterate_zero, id, hcoe] at h
  have h1 : a' 1 = 1 := by rw [ha']; simp [ha1]
  linarith
