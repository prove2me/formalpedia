-- Prove2me | solution 1 for ElliottHalberstam.sum_inv_le_one_add_log
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.103493+00:00
-- url     : https://prove2.me/submissions/261c05e3-bfaf-4c28-85d6-229bfc964ca0

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
omit [NeZero P] in
theorem solution {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
    rw [Real.log_div (by positivity) hNpos.ne'] at h1
    have h2 : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / ((N : ℝ) + 1) := by
      field_simp; ring
    rw [h2] at h1
    push_cast
    linarith
