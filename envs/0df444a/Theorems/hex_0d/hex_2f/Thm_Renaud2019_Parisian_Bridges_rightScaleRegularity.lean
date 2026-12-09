-- Prove2me | Theorems.hex_0d.hex_2f.Thm_Renaud2019_Parisian_Bridges_rightScaleRegularity
-- name    : Renaud2019.Parisian.Bridges.rightScaleRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:06.057253+00:00
-- url     : https://prove2.me/theorems/0d2f8c04-4ffb-5b4f-8805-1b23ad3c10fc
-- title:
--   Right scale derivative extends continuously to zero
-- statement:
--   A finite right derivative limit supplies the right boundary derivative and its continuous extension.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Order.LeftRight

open Filter Set
open scoped Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.rightScaleRegularity (W : ℝ → ℝ) (d : ℝ)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hlim : Tendsto (deriv W) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    let D (x : ℝ) := if x = 0 then d else deriv W x
    (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0) := by sorry
