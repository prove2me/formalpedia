-- Prove2me | Theorems.hex_0a.hex_d1.Thm_Kyprianou_Ch06_WorkerA_positiveHalfStableFromBrownianPassage
-- name    : Kyprianou.Ch06.WorkerA.positiveHalfStableFromBrownianPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:04:49.008524+00:00
-- url     : https://prove2.me/theorems/0ad10c11-6b0e-461d-95f2-0843765023e5
-- title:
--   Normalised positive half-stable process from Brownian passage
-- statement:
--   Given a standard Brownian process with continuous sample paths and measurable coordinates, there is a genuine Lévy process with nonnegative paths, almost surely monotone paths and Laplace transform exp(-t sqrt(q)).
-- source:
--   Kyprianou (2006), Chapter 1 Brownian first passage and Exercise 6.1.

import Theorems.hex_c0.hex_0d.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcessZeroBoundaryV2
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_fd.hex_b5.Thm_Kyprianou_Ch02_levyMonotoneOfNonnegativeMarginalsV1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveHalfStableFromBrownianPassage {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : NNReal → Omega → Real)
    (hB : Kyprianou.Ch01.IsLinearBrownian P B 1 0)
    (hMeas : ∀ t, Measurable (B t))
    (hContinuous : ∀ w, Continuous (fun t => B t w)) :
    ∃ X : NNReal → Omega → Real, IsLevyProcess X P ∧
      (∀ w t, 0 ≤ X t w) ∧
      (∀ᵐ w ∂P, Monotone (fun t => X t w)) ∧
      (∀ (t : NNReal) (q : Real), 0 ≤ q →
        Integrable (fun w => Real.exp (-q * X t w)) P ∧
        (∫ w, Real.exp (-q * X t w) ∂P) =
          Real.exp (-(t : Real) * (q ^ (1/2 : Real)))) := by
  sorry
