-- Prove2me | Theorems.hex_42.hex_c2.Thm_Kyprianou_Ch09_AppellLane_sourceActualSignedRestartIntegrable
-- name    : Kyprianou.Ch09.AppellLane.sourceActualSignedRestartIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T22:19:43.106118+00:00
-- url     : https://prove2.me/theorems/42c2f67f-96f8-55c9-bd3c-163cb209be6c
-- title:
--   Actual signed restart at the independent horizon
-- statement:
--   Use the actual stopped-state product law and independent exponential residual clock, with a signed integrable test.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The actual exponential-horizon restart is valid for signed payoffs integrable on survival,
with tests of the stopped position, fresh path and residual horizon. -/

theorem Kyprianou.Ch09.AppellLane.sourceActualSignedRestartIntegrable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (q : ℝ) (he : AEMeasurable e ν)
    (hE : ExponentialHorizon ν q e)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ)
    (H : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 → ℝ)
    (hH : Measurable H) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let U := fun ω => (T ω, X (T ω) ω)
    let Z := fun ω u => X (T ω+u) ω - X (T ω) ω
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let M := ν.map e
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    Integrable (fun r => H ((U r.1,Z r.1),r.2-(T r.1 : WithTop ℝ≥0)))
      ((P.prod M).restrict C) →
    (∫ p, C.indicator (fun r => H ((U r.1,Z r.1),
        r.2-(T r.1 : WithTop ℝ≥0))) p ∂(P.prod M)) =
    ∫ ω, Real.exp (-q*(T ω : ℝ)) *
      (∫ r : Ω × WithTop ℝ≥0, H ((U ω,fun s => X s r.1),r.2) ∂(P.prod M)) ∂P' := by sorry
