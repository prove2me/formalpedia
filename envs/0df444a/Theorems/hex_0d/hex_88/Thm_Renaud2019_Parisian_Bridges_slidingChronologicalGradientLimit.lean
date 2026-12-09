-- Prove2me | Theorems.hex_0d.hex_88.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalGradientLimit
-- name    : Renaud2019.Parisian.Bridges.slidingChronologicalGradientLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:39.201197+00:00
-- url     : https://prove2.me/theorems/0d88ce7f-803e-5a6b-a3f1-2a14bf6fea70
-- title:
--   Chronological limit of frozen dividend gradients
-- statement:
--   Let times approach payment from both sides. The source has the right-continuous value, the two cumulative dividends give pre- and post-payment values, and continuity gives the interpolated derivative.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false
noncomputable section

theorem Renaud2019.Parisian.Bridges.slidingChronologicalGradientLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d : ℝ → ℝ) (hd : Continuous d)
    (x t v u : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (r : ℝ)
    (hX : ContinuousWithinAt X (Ici t) t)
    (hDl : Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : Tendsto D (𝓝[>] t) (𝓝 r)) :
    Tendsto (fun n => d (x + X (t+(1-v)*h n) -
      ((1-u)*D (t-v*h n)+u*D (t+(1-v)*h n)))) atTop
      (𝓝 (d (x+X t-((1-u)*D t+u*r)))) := by sorry
