-- Prove2me | Theorems.hex_09.hex_1b.Thm_Kyprianou_Ch04_exercise45KLSCutoffStepV1
-- name    : Kyprianou.Ch04.exercise45KLSCutoffStepV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:37:33.65182+00:00
-- url     : https://prove2.me/theorems/091b3bef-6749-4f20-9276-b5f08b6e403b
-- title:
--   Large and closed small Poisson bands combine into a finite marked step process
-- statement:
--   Large and closed small Poisson bands combine into a finite marked step process
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Combine the large and closed small bands into one finite marked step process. -/
theorem Kyprianou.Ch04.exercise45KLSCutoffStepV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (w : Ω) (b a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (H : NNReal)
    (F : Finset (ℝ × ℝ))
    (hF : (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | a ≤ |x|}) =
      ∑ p ∈ F, Measure.dirac p)
    (hmem : ∀ p ∈ F, p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | a ≤ |x|}) :
    ∀ s : NNReal, s ≤ H →
      b * (s:ℝ) + Kyprianou.largeJumpProcess P ν N s w +
        Kyprianou.compensatedSmallJumpBand P ν N a s w =
      (b - ∫ x in {x : ℝ | a ≤ |x| ∧ |x| < 1}, x ∂ν) * (s:ℝ) +
        ∑ p ∈ F, if p.1 ≤ (s:ℝ) then p.2 else 0 := by
  sorry
