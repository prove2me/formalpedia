-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_a1_book_finalw
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T13:02:03.403118+00:00
-- url     : https://prove2.me/submissions/747441e0-6d09-4053-a43d-92c99e6f4006

import Mathlib
import Theorems.hex_bf.hex_5d.Thm_Helfgott_typeII_a1_mainbound_book_v12
import Theorems.hex_d4.hex_cd.Thm_Helfgott_a1_numeric_final7
import Theorems.hex_86.hex_1b.Thm_Helfgott_log_z_ge_15_6_book
open MeasureTheory
open Real
open scoped BigOperators Classical
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))

    (hz : 2.16e20 ≤ z)

    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))

    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))

    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)

    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))

    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))

    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :

    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤

      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *

        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by

  have hm := Helfgott.typeII_a1_mainbound_book_v12 z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16

  have hL : 15.6 ≤ Real.log (z ^ (1 / 3 : ℝ)) := Helfgott.log_z_ge_15_6_book z hz

  have hn := Helfgott.a1_numeric_final7 hL

  have hscale : 0 ≤ ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by positivity

  have hn2 := mul_le_mul_of_nonneg_right hn hscale

  exact hm.trans hn2
