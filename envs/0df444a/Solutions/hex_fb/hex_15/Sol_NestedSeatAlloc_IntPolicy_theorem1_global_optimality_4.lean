-- Prove2me | solution 4 for NestedSeatAlloc.IntPolicy.theorem1_global_optimality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:37.700331+00:00
-- url     : https://prove2.me/submissions/02c769d1-8281-403c-a61f-5a618d679e9b

import Mathlib
import Theorems.hex_a3.hex_b9.Thm_NestedSeatAlloc_IntPolicy_first_fare_positive_of_subdiff_condition
import Theorems.hex_20.hex_3b.Thm_NestedSeatAlloc_IntPolicy_theorem1_with_nonnegative_first_fare
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (h20 : SubdiffCondition P X f p) :
    IsOptimal P X f p := by
  have hf1 : 0 ≤ f 1 := (first_fare_positive_of_subdiff_condition P X f p hM hp h20).le
  exact (theorem1_with_nonnegative_first_fare P X f p hM hp h20 hf1).2
