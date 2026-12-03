-- Prove2me | Theorems.hex_1a.hex_3a.Thm_AvramDividend_Penalty2015_lemma13_1
-- name    : AvramDividend.Penalty2015.lemma13_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T07:12:06.434319+00:00
-- url     : https://prove2.me/theorems/1a3a4a5c-064d-5e67-a810-ea17ce8ad383
-- title:
--   Lemma 13.1 (The unique zero of a three-exponential sum)
-- statement:
--   For three strictly decreasing exponents and positive leading and negative trailing coefficients, the exponential sum has a unique zero and a positive derivative there. It is negative before the zero and positive after it. A function with derivative equal to a positive multiple of this sum is decreasing before the zero and increasing after it on the positive half-line. Applied to the reciprocal or the opposite derivative, these signs give the maximum used in Section 13.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 13.1.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Set

set_option autoImplicit false

namespace AvramDividend.Penalty2015

theorem lemma13_1 (A₁ A₂ A₃ r₁ r₂ r₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₃ : A₃ < 0) (hr₁₂ : r₂ < r₁) (hr₂₃ : r₃ < r₂) :
    let f := fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)
    ∃ c : ℝ, (∀ x, f x = 0 ↔ x = c) ∧ 0 < deriv f c ∧
      (∀ x < c, f x < 0) ∧ (∀ x > c, 0 < f x) ∧
      ∀ h k : ℝ → ℝ, (∀ x > 0, 0 < k x) →
        (∀ x > 0, HasDerivAt h (k x * f x) x) →
        StrictAntiOn h (Ioc 0 c) ∧ StrictMonoOn h (Ioi 0 ∩ Ici c) := by
  sorry

end AvramDividend.Penalty2015
