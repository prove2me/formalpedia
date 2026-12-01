-- Prove2me | solution 1 for Kyprianou.Ch02.bvLevyPositiveJumpSumMonotonePointwiseSummableV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:35:35.650153+00:00
-- url     : https://prove2.me/submissions/088e335d-4a2e-44f6-b6b9-ab4804d36fff

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (a b : ℝ≥0) (hab : a ≤ b)
    (hf : Summable fun s : Ioc (0 : ℝ≥0) a =>
      max (X s.1 ω - limUnder (nhdsWithin s.1 (Iio s.1)) (fun u => X u ω)) 0)
    (hg : Summable fun s : Ioc (0 : ℝ≥0) b =>
      max (X s.1 ω - limUnder (nhdsWithin s.1 (Iio s.1)) (fun u => X u ω)) 0) :
    (∑' s : Ioc (0 : ℝ≥0) a,
        max (X s.1 ω -
          limUnder (nhdsWithin s.1 (Iio s.1)) (fun u => X u ω)) 0) ≤
      ∑' s : Ioc (0 : ℝ≥0) b,
        max (X s.1 ω -
          limUnder (nhdsWithin s.1 (Iio s.1)) (fun u => X u ω)) 0 := by
  let i : Ioc (0 : ℝ≥0) a → Ioc (0 : ℝ≥0) b := fun s => ⟨s.1, s.2.1, s.2.2.trans hab⟩
  have hi : Function.Injective i := fun x y h => Subtype.ext (by simpa [i] using congrArg Subtype.val h)
  exact tsum_comp_le_tsum_of_inj hg (fun _ => le_max_right _ _) hi
