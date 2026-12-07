-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.shifted_dyadic_antitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:17:50.121482+00:00
-- url     : https://prove2.me/submissions/72d8b629-5ff4-4ae9-bc6d-a16df9a7ca1e

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem solution (t : ℝ≥0) :
    Antitone (fun n : ℕ => ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0)+1)/(2 : ℝ≥0)^n) := by
  apply antitone_nat_of_succ_le
  intro n
  let a := Nat.ceil (t * (2 : ℝ≥0)^n)
  have hc : Nat.ceil (t * (2 : ℝ≥0)^(n+1)) ≤ 2 * a := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_succ,← mul_assoc,mul_comm (2 : ℝ≥0)]
    exact mul_le_mul' (Nat.le_ceil _) le_rfl
  have hc' : (Nat.ceil (t * (2 : ℝ≥0)^(n+1)) : ℝ≥0) + 1 ≤ 2 * ((a : ℝ≥0) + 1) := by
    have h : (Nat.ceil (t * (2 : ℝ≥0)^(n+1)) : ℝ≥0) ≤ 2 * (a : ℝ≥0) := by
      exact_mod_cast hc
    have hh : (2*(a : ℝ≥0)+1) ≤ 2*((a : ℝ≥0)+1) := by rw [mul_add,mul_one]; gcongr; norm_num
    exact (show _ ≤ 2 * (a : ℝ≥0) + 1 by gcongr).trans hh
  rw [pow_succ, ← div_div]
  apply (div_le_iff₀ (by positivity)).2
  rw [div_mul_eq_mul_div, mul_comm (((a : ℝ≥0)+1)) 2]
  exact div_le_div_of_nonneg_right hc' (by positivity)

