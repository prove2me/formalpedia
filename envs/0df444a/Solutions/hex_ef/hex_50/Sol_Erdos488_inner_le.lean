-- Prove2me | solution 1 for Erdos488.inner_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:40:23.617034+00:00
-- url     : https://prove2.me/submissions/7c4dabc6-faf9-4104-b188-1bd5ee913379

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic
import Theorems.hex_5f.hex_28.Thm_Erdos488_sum_inv_Ico_le_log

section
open Finset Real

open scoped Classical

namespace Erdos488

lemma log_68_lt : log 68 < 4.25 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h1 : exp 4.25 = exp 1 ^ 4 * exp 0.25 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 4 < exp 1 ^ 4 :=
    pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num)
  have h3 : (1.25 : ℝ) ≤ exp 0.25 := by linarith [add_one_le_exp (0.25 : ℝ)]
  rw [h1]
  nlinarith [exp_pos 1, pow_pos (exp_pos 1) 4]

end Erdos488
end

open Finset Real
open scoped Classical
open Erdos488
theorem solution {u : ℕ} (hu : 66001 ≤ u) (s : Finset ℕ) :
    ∑ T ∈ s, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) ≤ 4.25 := by
  rw [← sum_filter]
  set q := u / 67
  have hq : 985 ≤ q := by omega
  calc ∑ T ∈ s with T < u ∧ u + 1 ≤ 67 * T, (1 / (T : ℝ))
      ≤ ∑ T ∈ Ico (q + 1) u, (1 / (T : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro T hT
          simp only [mem_filter] at hT
          simp only [mem_Ico]
          omega
        · intros; positivity
    _ ≤ log ((u : ℝ) - 1) - log (((q + 1 : ℕ) : ℝ) - 1) :=
        sum_inv_Ico_le_log (by omega) (by omega)
    _ ≤ log 68 := by
        push_cast
        simp only [add_sub_cancel_right]
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have hle : (u : ℝ) - 1 ≤ 68 * q := by
          have : u ≤ 68 * q + 1 := by omega
          have : (u : ℝ) ≤ 68 * q + 1 := by exact_mod_cast this
          linarith
        have h1 : log ((u : ℝ) - 1) ≤ log (68 * q) :=
          log_le_log (by have : (66001 : ℝ) ≤ u := by exact_mod_cast hu
                         linarith) hle
        rw [log_mul (by norm_num) hq0.ne'] at h1
        linarith
    _ ≤ 4.25 := log_68_lt.le
