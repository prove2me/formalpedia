-- Prove2me | Theorems.hex_09.hex_18.Thm_completedNaturalOriginalFutureJumpCountMeanV1
-- name    : completedNaturalOriginalFutureJumpCountMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:06:05.338855+00:00
-- url     : https://prove2.me/theorems/0918724b-0bb4-5bc0-a6e6-e1f9b1849357
-- title:
--   Exact conditional rectangle mean for actual Lévy jumps
-- statement:
--   Translate every actual future jump by the starting time and retain its jump size. The stationary whole shifted path law holds on every completed natural past event with the exact multiplicative event weight. Its intrinsic counts transfer by the trace sigma-algebra on valid paths, so the mean factorizes for arbitrary Borel marks.

import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Theorems.hex_2e.hex_2f.Thm_completedNaturalFuturePathLawOnPastEventV1
import Theorems.hex_39.hex_62.Thm_intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false


open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology

theorem completedNaturalOriginalFutureJumpCountMeanV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (hmR : ∀ w, Measurable (fun t => X t w))
    (hmL : ∀ w, Measurable (fun t => Function.leftLim (fun s => X s w) t))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hMean : ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w C ∂P)
        = referenceIntensity ν C)
    (s u : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w
      (Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B) * P A  := by sorry
