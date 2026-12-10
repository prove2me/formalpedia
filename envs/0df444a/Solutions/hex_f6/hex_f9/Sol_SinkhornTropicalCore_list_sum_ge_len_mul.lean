-- Prove2me | solution 1 for SinkhornTropicalCore.list_sum_ge_len_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:08:46.440928+00:00
-- url     : https://prove2.me/submissions/9dd0a612-a72b-4580-bf57-27f8d2080b02

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (μ : Int) :
    ∀ (xs : List Int), (∀ y ∈ xs, μ ≤ y) → (xs.length : Int) * μ ≤ xs.sum
  | [], _ => by simp
  | x :: xs, hall => by
    have hx : μ ≤ x := hall x (List.mem_cons_self ..)
    have ih := solution μ xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons]
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega
