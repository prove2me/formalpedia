-- Prove2me | solution 1 for Helfgott.divB_eq_of_mem_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T09:12:21.452946+00:00
-- url     : https://prove2.me/submissions/baaab165-3132-4fce-81ae-62fc041ecd0f

import Mathlib
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
open Complex Metric

open Helfgott in
theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by
  rw [divB, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hu,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c' R')) hu']
