-- Prove2me | Theorems.hex_27.hex_af.Thm_Kyprianou_Ch01_brownianFirstPassageStableParametersV2
-- name    : Kyprianou.Ch01.brownianFirstPassageStableParametersV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T14:24:14.448992+00:00
-- url     : https://prove2.me/theorems/27afa139-625a-4ef9-b9d0-caaf089cce9d
-- title:
--   Exercise 1.7: Brownian passage exponent with half-stable parameters
-- statement:
--   Identify the half-stable characteristic exponent and skewness β=1 explicitly for the Brownian first-passage process.
-- source:
--   Kyprianou (2006), Chapter 1 Exercise 1.7, printed p. 30, stable parameters α=1/2, β=1.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_bb.hex_eb.Def_Kyprianou_Ch01_McKeanRightContinuousFiltration
import Mathlib
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter Complex
open scoped NNReal ENNReal
set_option autoImplicit false
universe u

theorem Kyprianou.Ch01.brownianFirstPassageStableParametersV2
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ)
    (hB : Kyprianou.Ch01.IsLinearBrownian P B 1 0)
    (hMeas : ∀ t : ℝ≥0, Measurable (B t))
    (hContinuous : ∀ ω, Continuous (fun t : ℝ≥0 => B t ω))
    (s : ℝ) (hs : 0 < s) :
    let T : Ω → ℝ :=
      fun ω => match Kyprianou.Ch01.firstUpperPassage B s ω with
        | none => 0
        | some t => (t : ℝ);
    ∀ xi : ℝ,
      charFun (P.map T) xi =
        Complex.exp
          (-(((s * Real.sqrt (|xi|) : ℝ) : ℂ) *
            (1 - Complex.I *
              (((if 0 < xi then (1 : ℝ)
                  else if xi < 0 then -1 else 0) : ℝ) : ℂ)))) := by
  sorry
