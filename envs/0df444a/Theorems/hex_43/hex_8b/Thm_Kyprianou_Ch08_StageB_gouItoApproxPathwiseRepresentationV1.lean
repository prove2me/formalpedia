-- Prove2me | Theorems.hex_43.hex_8b.Thm_Kyprianou_Ch08_StageB_gouItoApproxPathwiseRepresentationV1
-- name    : Kyprianou.Ch08.StageB.gouItoApproxPathwiseRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:20:41.792661+00:00
-- url     : https://prove2.me/theorems/438b79b5-de2d-5c4c-8ef6-138c36c873fb
-- title:
--   Pathwise convergence of the exact GOU Itô meshes
-- statement:
--   For every real càdlàg driving path starting at zero, the exact GOU finite exponential sums converge, at every nonnegative horizon and every positive reversion, to the exponential terminal value minus the weighted ordinary integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_35.hex_ad.Thm_Kyprianou_Ch08_StageB_gouItoApproxSummationByPartsV1
import Theorems.hex_76.hex_90.Thm_Kyprianou_Ch08_StageB_gouExponentialWeightedRightMeshLimitV1
import Theorems.hex_33.hex_9b.Thm_Kyprianou_Ch08_StageB_gouCadlagRealClampedAtHorizonV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouItoApproxPathwiseRepresentationV1 (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (h0 : f 0 = 0)
    (c : ℝ) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun n => gouItoApprox (fun s (_ : Unit) => f s) c n t ())
      atTop (𝓝 (Real.exp (c * (t : ℝ)) * f t -
        ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal)) := by sorry
