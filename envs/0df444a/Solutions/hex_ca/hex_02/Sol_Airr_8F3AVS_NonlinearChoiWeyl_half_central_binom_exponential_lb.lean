-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_exponential_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:36:37.044152+00:00
-- url     : https://prove2.me/submissions/a581dab2-468b-453c-96fc-05d7d7109f8d

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_64.hex_75.Thm_Airr_8F3AVS_NonlinearChoiWeyl_half_central_binom_recurrence

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution : ∀ n : Nat, n ≥ 1 →
    n * binom (2 * n - 1) n ≥ 4 ^ (n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => decide
    | succ k =>
      have hk : k + 1 ≥ 1 := by omega
      have ihk := ih hk
      have hrec := half_central_binom_recurrence (k + 1) hk
      have heq1 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
      rw [heq1]
      rw [hrec]
      have hstep : 2 * (2 * (k + 1) + 1) ≥ 4 * (k + 1) := by omega
      have hmul : 2 * (2 * (k + 1) + 1) * binom (2 * (k + 1) - 1) (k + 1) ≥
          4 * (k + 1) * binom (2 * (k + 1) - 1) (k + 1) :=
        Nat.mul_le_mul_right (binom (2 * (k + 1) - 1) (k + 1)) hstep
      have hassoc : 4 * (k + 1) * binom (2 * (k + 1) - 1) (k + 1) =
          4 * ((k + 1) * binom (2 * (k + 1) - 1) (k + 1)) := Nat.mul_assoc 4 (k + 1) _
      have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 * ((k + 1) * binom (2 * (k + 1) - 1) (k + 1)) ≥ 4 * 4 ^ k :=
        Nat.mul_le_mul_left 4 ihk
      have hsubk : (k + 1) - 1 = k := by omega
      rw [hsubk] at ihk
      have hsub2 : (k + 2) - 1 = k + 1 := by omega
      rw [hsub2, hpow]
      omega
