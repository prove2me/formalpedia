-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integral_jointKernel_of_productLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:39.68262+00:00
-- url     : https://prove2.me/submissions/9af9b807-f025-490d-882c-19cc55466402

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E G : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (S : Ω → E) (U V : Ω → G) (hS : Measurable S) (hU : Measurable U) (hV : Measurable V)
    (hLaw : μ.map (fun w => (S w,U w)) = (μ.map S).prod (ν.map V))
    (K : E × G → ℝ) (hK : Measurable K) (hB : ∀ z, |K z| ≤ 1) :
    (∫ w, K (S w,U w) ∂μ) = ∫ w, (∫ v, K (S w,V v) ∂ν) ∂μ := by
  have hI : Integrable K ((μ.map S).prod (ν.map V)) := by
    apply (integrable_const (1 : ℝ)).mono' hK.aestronglyMeasurable
    exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hB z
  have hm := hK.stronglyMeasurable.integral_prod_right' (ν := ν.map V)
  rw [← integral_map_of_stronglyMeasurable (hS.prodMk hU) hK.stronglyMeasurable,
      hLaw, integral_prod K hI, integral_map_of_stronglyMeasurable hS hm]
  congr 1
  funext w
  exact integral_map_of_stronglyMeasurable hV
    (hK.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
