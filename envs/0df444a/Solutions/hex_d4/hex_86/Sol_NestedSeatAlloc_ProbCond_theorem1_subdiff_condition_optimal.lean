-- Prove2me | solution 1 for NestedSeatAlloc.ProbCond.theorem1_subdiff_condition_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:21.567355+00:00
-- url     : https://prove2.me/submissions/97160b7b-df9c-490b-a6d5-c526e9766ff1

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_12.hex_41.Def_NestedSeatAlloc_ProbCond_Model
import Definitions.hex_00.hex_53.Def_NestedSeatAlloc_IntPolicy_CLBI
import Theorems.hex_a3.hex_b9.Thm_NestedSeatAlloc_IntPolicy_first_fare_positive_of_subdiff_condition
import Theorems.hex_20.hex_3b.Thm_NestedSeatAlloc_IntPolicy_theorem1_with_nonnegative_first_fare

set_option autoImplicit false

namespace Round5DocsTransport
open MeasureTheory ProbabilityTheory
local notation "IP" => NestedSeatAlloc.IntPolicy.revenue
local notation "PC" => NestedSeatAlloc.ProbCond.revenue
lemma revenue_eq (f p x : ℕ → ℝ) (k : ℕ) (s : ℝ) : PC f p x k s = IP f p x k s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more k ih ih2 =>
    simp only [NestedSeatAlloc.ProbCond.revenue, NestedSeatAlloc.IntPolicy.revenue]
    split_ifs <;> simp only [ih2]
lemma exp_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) :
    NestedSeatAlloc.ProbCond.expRevenue P X f p k = NestedSeatAlloc.IntPolicy.expRevenue P X f p k := by
  funext s
  unfold NestedSeatAlloc.ProbCond.expRevenue NestedSeatAlloc.IntPolicy.expRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (fun i => X i ω) k s
lemma cond_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    NestedSeatAlloc.ProbCond.condRevenue P X f p k y = NestedSeatAlloc.IntPolicy.condRevenue P X f p k y := by
  funext s
  unfold NestedSeatAlloc.ProbCond.condRevenue NestedSeatAlloc.IntPolicy.condRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (Function.update (fun i => X i ω) k y) k s
end Round5DocsTransport

open MeasureTheory ProbabilityTheory NestedSeatAlloc.ProbCond
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (h20 : SubdiffCondition P X f p) :
    (∀ k, 1 ≤ k → ∀ y, 0 ≤ y → ConcaveOn ℝ (Set.Ici 0) (condRevenue P X f p (k + 1) y)) ∧
      IsOptimal P X f p := by
  have hMi : NestedSeatAlloc.IntPolicy.IsSeatModel P X f :=
    ⟨hM.isProb, hM.meas, hM.indep, hM.nonneg, hM.fare_strictAnti⟩
  have hpi : NestedSeatAlloc.IntPolicy.IsProtectionPolicy p := hp
  have hsi : NestedSeatAlloc.IntPolicy.SubdiffCondition P X f p := by
    intro j hj
    simpa only [InSubdiff, NestedSeatAlloc.IntPolicy.InSubdiff, Round5DocsTransport.exp_eq] using h20 j hj
  have hf1 := (NestedSeatAlloc.IntPolicy.first_fare_positive_of_subdiff_condition P X f p hMi hpi hsi).le
  obtain ⟨hc, ho⟩ := NestedSeatAlloc.IntPolicy.theorem1_with_nonnegative_first_fare P X f p hMi hpi hsi hf1
  constructor
  · intro j hj y hy
    rw [Round5DocsTransport.cond_eq]
    exact hc j hj y hy
  · intro q hq j hj s hs
    simpa only [Round5DocsTransport.exp_eq] using ho q hq j hj s hs
