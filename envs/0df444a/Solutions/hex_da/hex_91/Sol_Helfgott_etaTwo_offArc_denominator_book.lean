-- Prove2me | solution 1 for Helfgott.etaTwo_offArc_denominator_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T01:58:28.351086+00:00
-- url     : https://prove2.me/submissions/ba2d5b38-ff29-4920-9fcb-dcaebcda78b6

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Theorems.hex_90.hex_a4.Thm_Helfgott_majorArcs_mem_of_approx_book
open MeasureTheory
open Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

open Helfgott

theorem solution (n : ℕ) (y δ : ℝ) (a : ℤ) (q : ℕ)
    (α : AddCircle (1 : ℝ)) (hy : 0 < y) (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)))
    (hα : α ∉ majorArcs 8 n y) :
    (n : ℝ) ≤ max 1 (|δ| / 8) * (q : ℝ) := by
  by_contra hle
  push_neg at hle
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hmax1 : (1 : ℝ) ≤ max 1 (|δ| / 8) := le_max_left _ _
  have h1 : (q : ℝ) < (n : ℝ) := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hmax1 hq0) hle
  have h2 : |δ| * (q : ℝ) < 8 * (n : ℝ) := by
    have hle2 : |δ| / 8 * (q : ℝ) ≤ max 1 (|δ| / 8) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq0
    nlinarith
  exact hα (majorArcs_mem_of_approx_book hy (by norm_num) hq1 hcop happrox h1.le h2)
