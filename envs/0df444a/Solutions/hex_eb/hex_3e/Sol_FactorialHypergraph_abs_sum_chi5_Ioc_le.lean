-- Prove2me | solution 1 for FactorialHypergraph.abs_sum_chi5_Ioc_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:38.864141+00:00
-- url     : https://prove2.me/submissions/1dcf9d4e-5fbe-4cff-b4b0-a53329a8a146

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_45.hex_4f.Thm_FactorialHypergraph_abs_sum_chi5_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (M N : ℕ) : |∑ n ∈ Finset.Ioc M N, chi5 n| ≤ 2 := by
  rcases le_or_gt M N with h | h
  · have hcons := Finset.sum_Ioc_consecutive (fun n => chi5 n) (Nat.zero_le M) h
    have h1 : ∑ n ∈ Finset.Ioc M N, chi5 n
        = (∑ n ∈ Finset.Icc 1 N, chi5 n) - ∑ n ∈ Finset.Icc 1 M, chi5 n := by
      have e : ∀ k : ℕ, Finset.Ioc 0 k = Finset.Icc 1 k := fun _ => rfl
      rw [e, e] at hcons
      linarith [hcons]
    rw [h1]
    calc |(∑ n ∈ Finset.Icc 1 N, chi5 n) - ∑ n ∈ Finset.Icc 1 M, chi5 n|
        ≤ |∑ n ∈ Finset.Icc 1 N, chi5 n| + |∑ n ∈ Finset.Icc 1 M, chi5 n| := abs_sub _ _
      _ ≤ 2 := by linarith [abs_sum_chi5_le N, abs_sum_chi5_le M]
  · rw [Finset.Ioc_eq_empty (by omega)]
    norm_num
end FactorialHypergraph
