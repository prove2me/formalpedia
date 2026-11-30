-- Prove2me | solution 2 for FactorialHypergraph.abs_sum_chi5_Ioc_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:44:13.429298+00:00
-- url     : https://prove2.me/submissions/801f659e-9cfc-4dd3-959b-4ba065feb8aa

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (M N : ℕ) : |∑ n ∈ Finset.Ioc M N, chi5 n| ≤ 2 := by
  have key : ∀ N : ℕ, chi5 N + chi5 (N+1) + chi5 (N+2) + chi5 (N+3) + chi5 (N+4) = 0 := by
    intro N
    have h := Nat.mod_lt N (by norm_num : 5 > 0)
    unfold chi5
    rw [Nat.add_mod N 1, Nat.add_mod N 2, Nat.add_mod N 3, Nat.add_mod N 4]
    interval_cases (N % 5) <;> norm_num
  have bound : ∀ N : ℕ, |∑ n ∈ Finset.range N, chi5 n| ≤ 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N < 5
      · interval_cases N <;> norm_num [Finset.sum_range_succ, chi5]
      · obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
        have e : ∑ n ∈ Finset.range (m + 5), chi5 n = ∑ n ∈ Finset.range m, chi5 n := by
          simp only [Finset.sum_range_succ]
          have := key m
          rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring, show m + 3 + 1 = m + 4 by ring] at *
          linarith
        rw [e]; exact ih m (by omega)
  by_cases hMN : M ≤ N
  · have hI : Finset.Ioc M N = Finset.Ico (M + 1) (N + 1) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sub _ (by omega)]
    have h1 := bound (N + 1)
    have h2 := bound (M + 1)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp

