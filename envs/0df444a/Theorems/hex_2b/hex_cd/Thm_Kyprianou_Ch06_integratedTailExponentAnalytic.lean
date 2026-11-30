-- Prove2me | Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_integratedTailExponentAnalytic
-- name    : Kyprianou.Ch06.integratedTailExponentAnalytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:15:39.52488+00:00
-- url     : https://prove2.me/theorems/2bcd6c14-3a5e-5f81-8fbd-c8ff3e96f9f6
-- title:
--   Exponentials of integrated-tail exponents are analytic on the right half-plane
-- statement:
--   A nonnegative integrated-tail density with integrable unit Laplace kernel defines a Lévy measure with finite truncated first moment; its killed subordinator exponent has holomorphic exponential transforms continuous to the boundary.
-- source:
--   Kyprianou (2006), Exercise 6.5; Chapter 2 subordinator analytic extension.

import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem integratedTailExponentAnalytic (g : ℝ → ℝ) (hg : Measurable g)
    (hpos : ∀ t, 0 < t → 0 ≤ g t)
    (hi : IntegrableOn (fun t => (1-Real.exp (-t))*g t) (Ioi 0))
    (k d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (s : NNReal) :
    let E : ℂ → ℂ := fun z => (k:ℂ) + (d:ℂ)*z +
      ∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ)))*(↑(c*g t):ℂ)
    DiffContOnCl ℂ (fun z => Complex.exp (-((s:ℝ):ℂ)*E z))
      {z : ℂ | 0 < z.re} := by
  sorry
end Kyprianou.Ch06
