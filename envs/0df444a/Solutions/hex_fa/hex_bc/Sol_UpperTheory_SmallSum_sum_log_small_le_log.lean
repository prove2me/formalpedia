-- Prove2me | solution 1 for UpperTheory.SmallSum.sum_log_small_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:02.767309+00:00
-- url     : https://prove2.me/submissions/4938ba7e-67c1-4487-9668-ab549c8d67f4

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Theorems.hex_61.hex_f3.Thm_UpperTheory_SmallSum_sum_log_small_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset
namespace UpperTheory.SmallSum
theorem _root_.solution {Q n : ℕ} {x C : ℝ} (hQ : Q ≠ 0) (hQn : Q ≤ n ^ 2) (hx : 0 < x) (hn : (n : ℝ) ≤ x ^ C)
    (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l ≤ 2 * C * Real.log x + 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hQn
    exact hQ hQn
  have h1 := sum_log_small_le hQ T hT
  have h2 : Real.log Q ≤ Real.log ((n : ℝ) ^ 2) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ) (by exact_mod_cast hQn)
  have h3 : Real.log (n : ℝ) ≤ C * Real.log x := by
    rw [← Real.log_rpow hx]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith
end UpperTheory.SmallSum
