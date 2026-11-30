-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.normalisedRenewalDiscountExpectation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:11:03.182915+00:00
-- url     : https://prove2.me/submissions/3718985d-e694-4627-9fc7-cf3b488f1f0b

import Mathlib
import Theorems.hex_93.hex_18.Thm_Kyprianou_Ch06_WorkerC1_integralOfDominatedNonnegativeSeries
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (D : Nat → Omega → Real) (c r : Real) (hc : 0 < c)
    (hr : 0 ≤ r ∧ r < 1) (hm : ∀ i, Measurable (D i))
    (hb : ∀ i w, 0 ≤ D i w ∧ D i w ≤ r^i)
    (h0 : ∀ w, D 0 w = 1)
    (hNorm : c = 1 - ∫ w, D 1 w ∂P)
    (hRenew : ∀ i, (∫ w, D (i+1) w ∂P) =
      (∫ w, D i w ∂P) * (∫ w, D 1 w ∂P)) :
    (∫ w, c * ∑' i, D i w ∂P) = 1 := by
  let a := ∫ w, D 1 w ∂P
  have ha : 0 ≤ a := integral_nonneg fun w => (hb 1 w).1
  have halt : a < 1 := by change c = 1-a at hNorm; linarith
  have hI (i : Nat) : (∫ w, D i w ∂P) = a^i := by
    induction i with
    | zero => simp [h0]
    | succ i ih => rw [hRenew i,ih,pow_succ]
  have hs := Kyprianou.Ch06.WorkerC1.integralOfDominatedNonnegativeSeries P D
    (fun i => r^i) (summable_geometric_of_lt_one hr.1 hr.2) hm
    (fun i w => (hb i w).1) (fun i => pow_nonneg hr.1 i) (fun i w => (hb i w).2)
  rw [integral_const_mul,hs.2.2]
  simp_rw [hI]
  rw [tsum_geometric_of_lt_one ha halt]
  have hne : 1-a ≠ 0 := ne_of_gt (sub_pos.mpr halt)
  change c = 1-a at hNorm
  rw [hNorm, mul_inv_cancel₀ hne]
