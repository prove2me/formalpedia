-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesCoordinateLeftLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:44:20.507977+00:00
-- url     : https://prove2.me/submissions/052a9463-5222-428a-a2a4-1f6acff31067

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (f : ℝ≥0→ℝ)
    (h : ∀ t : ℝ≥0, A t = f t) (u : ℝ) (hu : 0 < u) :
    leftLim (fun s : ℝ => f s.toNNReal) u = leftLim A u := by
  apply leftLim_eq_of_tendsto
  refine (A.mono.tendsto_leftLim u).congr' ?_
  have hpos : ∀ᶠ s in 𝓝[<] u, 0 ≤ s := mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hu)
  filter_upwards [hpos] with s hs
  have H := h s.toNNReal
  rwa [Real.coe_toNNReal _ hs] at H
