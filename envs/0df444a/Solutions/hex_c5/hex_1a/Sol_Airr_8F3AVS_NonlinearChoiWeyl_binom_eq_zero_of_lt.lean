-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:35:13.623278+00:00
-- url     : https://prove2.me/submissions/e9bf2971-5108-4eac-afe9-116e3546578d

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]
