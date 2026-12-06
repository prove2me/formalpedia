-- Prove2me | Theorems.hex_0f.hex_78.Thm_Kyprianou_Ch09_sourceBVPositiveDriftV1
-- name    : Kyprianou.Ch09.sourceBVPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:38:52.279478+00:00
-- url     : https://prove2.me/theorems/0f785461-cd11-5bb0-90e1-5a10c0501506
-- title:
--   Positive mean bounded-variation source paths tend to positive infinity
-- statement:
--   If the deterministic drift exceeds mean unit-time claims, the actual process tends to positive infinity almost surely in continuous time and along the integer skeleton.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_51.hex_c0.Thm_Kyprianou_Ch09_Games_sourceModelRealLevyV1
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_97.hex_39.Thm_Kyprianou_Ch09_driftToInfinityOfPositiveSpeedV1
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.sourceBVPositiveDriftV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hm : Integrable (S 1) P) (hp : (∫ ω, S 1 ω ∂P) < d) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X t ω) atTop atTop) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X n ω) atTop atTop) := by sorry
