-- Prove2me | solution 1 for GlobalTheory.LocalInverseProduct.fderiv_partial_eq
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:51.189007+00:00
-- url     : https://prove2.me/submissions/600db65c-35b3-4578-adf2-75e0022c978d

import Mathlib

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution {G : E × E → E} {p : E × E} (hG : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun ξ => G (p.1, ξ)) p.2 = (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ E E) := by
  have hf : HasFDerivAt (fun ξ : E => (p.1, ξ)) (ContinuousLinearMap.inr ℝ E E) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have hG' : HasFDerivAt G (fderiv ℝ G p) (p.1, p.2) := hG.hasFDerivAt
  exact (hG'.comp p.2 hf).fderiv

