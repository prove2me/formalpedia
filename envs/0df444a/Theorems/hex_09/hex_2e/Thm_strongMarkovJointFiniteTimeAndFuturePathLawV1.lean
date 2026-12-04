-- Prove2me | Theorems.hex_09.hex_2e.Thm_strongMarkovJointFiniteTimeAndFuturePathLawV1
-- name    : strongMarkovJointFiniteTimeAndFuturePathLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:30:12.126555+00:00
-- url     : https://prove2.me/theorems/092e0eb6-4c5c-5727-903d-16a092408e2c
-- title:
--   Joint law of the finite stopping time and the shifted Lévy path
-- statement:
--   For a Lévy process in its completed natural filtration, restrict to the event that an extended stopping time is finite. The joint distribution of its finite value and the path increments after it is the product of the restricted stopping-time law and the original path law.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.12: proof of the resolvent criterion.

import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem strongMarkovJointFiniteTimeAndFuturePathLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (S : Ω → NNReal) (hS : Measurable S)
    (hSτ : ∀ w, τ w ≠ ⊤ → τ w = (S w : WithTop NNReal))
    (hShift : AEMeasurable (fun w u => X (S w + u) w - X (S w) w)
      (P.restrict {w | τ w ≠ ⊤}))
    (hOrig : Measurable (fun w u => X u w)) :
    (P.restrict {w | τ w ≠ ⊤}).map (fun w => (S w, fun u => X (S w+u) w-X (S w) w)) =
      ((P.restrict {w | τ w ≠ ⊤}).map S).prod (P.map (fun w u => X u w)) := by sorry
