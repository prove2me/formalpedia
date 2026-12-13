-- Prove2me | Theorems.hex_01.hex_d7.Thm_HlibiciucLeahu2026_eqn_2_9_2_10
-- name    : HlibiciucLeahu2026.eqn_2_9_2_10
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:05.279153+00:00
-- url     : https://prove2.me/theorems/01d7da76-5793-50cd-8a6f-35756fe8d0ab
-- title:
--   (2.9), (2.10): survival and straddle probabilities
-- statement:
--   P(X > t, Y > t) = 1 - FW(t) and P(min ≤ t < max) = FW(t) - FZ(t).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Eqs. (2.9), (2.10)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem eqn_2_9_2_10 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real {p : ℝ × ℝ | t < p.1 ∧ t < p.2} = 1 - cdfMin μ t ∧
    μ.real {p : ℝ × ℝ | min p.1 p.2 ≤ t ∧ t < max p.1 p.2} = cdfMin μ t - cdfMax μ t := by
  sorry

end HlibiciucLeahu2026
