-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_pow_Icc_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:48:11.371127+00:00
-- url     : https://prove2.me/submissions/98c5fcf4-40c8-4078-b431-ed809cfd5a0a

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {x : ℝ} (hx : 2 ≤ x) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, (x ^ k)⁻¹ ≤ (x * (x - 1))⁻¹ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (0 : ℝ) < x - 1 := by linarith
  have key : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (x ^ k)⁻¹ ≤ (x * (x - 1))⁻¹ - (x ^ M * (x - 1))⁻¹ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1)]
      have hpM : (0 : ℝ) < x ^ M := by positivity
      have hstep : (x ^ (M + 1))⁻¹ = (x ^ M * (x - 1))⁻¹ - (x ^ (M + 1) * (x - 1))⁻¹ := by
        field_simp
        ring
      linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
    positivity
  · have h := key M hM
    have h2 : (0 : ℝ) ≤ (x ^ M * (x - 1))⁻¹ := by positivity
    linarith
end FactorialHypergraph
