-- Prove2me | solution 1 for FactorialHypergraph.geom_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:28.749917+00:00
-- url     : https://prove2.me/submissions/64a992dd-1909-4ac8-90ce-81c61b2d4044

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_47.hex_98.Thm_FactorialHypergraph_geom_range_le
import Theorems.hex_59.hex_6a.Thm_FactorialHypergraph_one_add_le_one_div

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, r ^ k ≤ r ^ 2 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  have key : ∑ k ∈ Finset.Icc 2 M, r ^ k + 1 + r ≤ 1 / (1 - r) := by
    rcases le_or_gt 2 M with h | h
    · have hrange : Finset.range (M + 1) = Finset.Icc 0 M := by
        ext x; simp [Finset.mem_Icc, Finset.mem_range]
      have hsplit : ∑ k ∈ Finset.range (M + 1), r ^ k
          = 1 + r + ∑ k ∈ Finset.Icc 2 M, r ^ k := by
        rw [hrange, show Finset.Icc 0 M = insert 0 (insert 1 (Finset.Icc 2 M)) by
          ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp
        ring
      have h1 := geom_range_le hr0 hr1 (M + 1)
      rw [hsplit] at h1
      linarith
    · have hempty : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty]
      simpa using one_add_le_one_div hr0 hr1
  have heq : (1 : ℝ) / (1 - r) - 1 - r = r ^ 2 / (1 - r) := by
    field_simp; ring
  linarith
end FactorialHypergraph
