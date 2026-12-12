-- Prove2me | solution 2 for WoodallGCD.singleton_chain_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:54:00.745168+00:00
-- url     : https://prove2.me/submissions/7d3b9192-1759-49b7-a19d-013677719550

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec

open WoodallGCD

theorem solution (τ i0 j : Nat) (hi0 : i0 < τ) (_hj : j < τ) (hne : j ≠ i0) :
    (if i0 > j then (τ : Int) else 0) + (j : Int) - (i0 : Int) ≥ 1 := by
  cases (inferInstance : Decidable (i0 > j)) with
  | isTrue h => rw [ite_eq_left_dec h]; omega
  | isFalse h => rw [ite_eq_right_dec h]; omega
