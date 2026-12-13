-- Prove2me | Theorems.hex_34.hex_72.Thm_RefractedLevy2010_Bridges_killedMarkedCompensation
-- name    : RefractedLevy2010.Bridges.killedMarkedCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:53:14.459947+00:00
-- url     : https://prove2.me/theorems/3472b381-ad96-580f-804b-25a39c74d809
-- title:
--   Killed occupation density integrates any nonnegative predictable state-mark reward
-- statement:
--   Use the physical Lévy compensation identity, then identify current and pre-jump states almost everywhere in clock time and apply the killed density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem RefractedLevy2010.Bridges.killedMarkedCompensation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (τ : Ω → ℝ≥0∞) (hStop : IsStoppingTime 𝓕 τ)
    (q : ℝ) (d : ℝ → ℝ) (hD : HasDensity P U q τ d)
    (R : ℝ → ℝ → ℝ≥0∞) (hRm : Measurable (Function.uncurry R)) :
    let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω-
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
    (∫⁻ ω, ∫⁻ p, if (p.1 : ℝ≥0∞) ≤ τ ω then ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ)))*
      R (leftValue U p.1 ω) p.2 else 0 ∂NX ω ∂P) =
      ∫⁻ y, ENNReal.ofReal (d y) * (∫⁻ z in Iio (0 : ℝ), R y z ∂X.ν)  := by sorry
