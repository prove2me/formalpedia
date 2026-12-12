-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:50:10.319583+00:00
-- url     : https://prove2.me/submissions/99338949-632f-42ba-bfef-d4db11e27b15

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_b5.hex_d8.Thm_NonCommutativeEvolutionaryDynamics_binom_self

open NonCommutativeEvolutionaryDynamics

theorem solution : ∀ n k : Nat, k ≤ n → binom n k = binom n (n - k)
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by
      rw [Nat.sub_zero, binom_self]
      rfl
  | n + 1, k + 1, hle =>
      if heq : k + 1 = n + 1 then by
        have hkn : k = n := by omega
        subst hkn
        have h1 : binom (k + 1) (k + 1) = 1 := binom_self (k + 1)
        have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
        rw [hsub]
        have h0 : binom (k + 1) 0 = 1 := rfl
        omega
      else by
        have hk : k ≤ n := by omega
        have hk1 : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        have h1 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
        have h2 : binom (n + 1) (n - (k + 1) + 1) = binom n (n - (k + 1)) + binom n (n - (k + 1) + 1) := rfl
        rw [h1, h2]
        have ih1 := solution n k hk
        have ih2 := solution n (k + 1) hk1
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        rw [hsub2, ← ih1, ← ih2, Nat.add_comm]
