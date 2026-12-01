-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.geometricTsumTwoMulAdd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:58:24.275808+00:00
-- url     : https://prove2.me/submissions/0b10d780-6a6e-4fb6-a5f6-8aad55bd4f4d

import Mathlib
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (a : Real) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∑' i : Nat, ((2*(i:Real)+1) * a ^ i)) = (1 + a) / (1 - a) ^ 2 := by
  have ha_norm : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ha0]
    exact ha1
  have hsum_a : Summable (fun i : Nat => a ^ i) :=
    summable_geometric_of_lt_one ha0 ha1
  have hsum_ia : Summable (fun i : Nat => (i:Real) * a ^ i) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := Real) 1 ha_norm
    simpa using h
  have h2 : Summable (fun i : Nat => (2:Real) * ((i:Real) * a ^ i)) :=
    hsum_ia.mul_left 2
  have htsum_a : (∑' i : Nat, a ^ i) = (1 - a)⁻¹ :=
    tsum_geometric_of_lt_one ha0 ha1
  have htsum_ia : (∑' i : Nat, (i:Real) * a ^ i) = a / (1 - a) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one ha_norm
  have htsum_2 : (∑' i : Nat, (2:Real) * ((i:Real) * a ^ i))
      = 2 * (a / (1 - a)^2) := by
    rw [tsum_mul_left, htsum_ia]
  have heq : (fun i : Nat => ((2*(i:Real)+1) * a ^ i))
      = (fun i : Nat => 2 * ((i:Real) * a ^ i) + a ^ i) := by
    funext i; ring
  rw [heq, h2.tsum_add hsum_a, htsum_2, htsum_a]
  have h1a : (1 - a) ≠ 0 := by
    have : a < 1 := ha1
    linarith
  field_simp
  ring
