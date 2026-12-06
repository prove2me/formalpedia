-- Prove2me | Theorems.hex_0e.hex_29.Thm_Kyprianou_Ch09_McKean_mckeanFiniteThresholdContact
-- name    : Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:03.308435+00:00
-- url     : https://prove2.me/theorems/0e29ae54-249a-5df0-a861-ab3e9947a04e
-- title:
--   Actual contact at finite McKean strict lower passage
-- statement:
--   At a finite first strict lower passage of the shifted source path, its value is at or below the McKean threshold, almost surely. The inequality permits continuous contact with the threshold.
-- source:
--   Kyprianou (2006), Theorem 9.2 proof, pp. 243–244.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

theorem Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    ∀ x : ℝ,
      let m := killedInfimumMoment P ν X e
      let z := Real.log (K*m)
      let τ := firstStrictBelow (fun t ω => x + X t ω) z
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) → x + X t ω ≤ z := by
  sorry
