-- Prove2me | solution 1 for Helfgott.expSum_continuous_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:55:40.586814+00:00
-- url     : https://prove2.me/submissions/75151392-2a38-4a32-8398-8758a80f80eb

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous (expSum a) := by
  have hf : ∀ n : ℕ, Continuous fun α : AddCircle (1:ℝ) => a n * fourier (n : ℤ) α := by
    intro n
    exact continuous_const.mul (fourier (n : ℤ)).continuous
  have hfu : ∀ n (x : AddCircle (1:ℝ)), ‖a n * fourier (n : ℤ) x‖ ≤ ‖a n‖ := by
    intro n x
    have h1 : ‖(fourier (n : ℤ)) x‖ = 1 := by
      rw [fourier_apply]
      simpa using (AddCircle.toCircle ((n : ℤ) • x)).norm_coe
    rw [norm_mul, h1, mul_one]
  exact continuous_tsum (f := fun n α => a n * fourier (n : ℤ) α) hf ha hfu
