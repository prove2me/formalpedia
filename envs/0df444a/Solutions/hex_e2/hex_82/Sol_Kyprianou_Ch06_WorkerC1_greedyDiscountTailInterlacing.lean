-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyDiscountTailInterlacing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:51:07.336337+00:00
-- url     : https://prove2.me/submissions/bcc2f4fb-9c95-4483-91b7-8edcbbe9eb1f

import Mathlib
import Theorems.hex_e8.hex_33.Thm_Kyprianou_Ch06_WorkerC1_greedyContactInterlacing
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal) (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n))
    (h₀ : y 0 ≤ x 0) (h₁ : x 0 ≤ y 1)
    (f : WithTop NNReal → Real) (hf : Antitone f) (hn : ∀ t, 0 ≤ f t)
    (hsx : Summable (fun i => f (x i))) (hsy : Summable (fun i => f (y i))) :
    0 ≤ (∑' i, f (y i)) - (∑' i, f (x i)) ∧
      (∑' i, f (y i)) - (∑' i, f (x i)) ≤ f (y 0) := by
  have h (N : Nat) := Kyprianou.Ch06.WorkerC1.greedyContactInterlacing
    R hR y x hy hx h₀ h₁ f hf hn N
  have hlim : Tendsto (fun N => (∑ i ∈ Finset.range N, f (y i)) -
      (∑ i ∈ Finset.range N, f (x i))) atTop
      (nhds ((∑' i, f (y i)) - (∑' i, f (x i)))) :=
    hsy.hasSum.tendsto_sum_nat.sub hsx.hasSum.tendsto_sum_nat
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun N => (h N).2.1),
    le_of_tendsto hlim (Eventually.of_forall fun N => (h N).2.2)⟩
