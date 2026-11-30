-- Prove2me | solution 2 for FactorialHypergraph.not_twentyfive_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:26.947664+00:00
-- url     : https://prove2.me/submissions/5fa0024a-09be-4cfa-9508-573f7d756ebf

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (i : ℕ) : ¬ (25 ∣ fq i) := by
  intro h
  unfold fq at h
  have h1 : (i ^ 2 + 3 * i + 1) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have h2 : (i ^ 2 + 3 * i + 1) % 25 = ((i % 25) ^ 2 + 3 * (i % 25) + 1) % 25 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have h3 : i % 25 < 25 := Nat.mod_lt _ (by norm_num)
  rw [h2] at h1
  interval_cases (i % 25) <;> simp_all

