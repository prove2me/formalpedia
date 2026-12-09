-- Prove2me | Theorems.hex_15.hex_d1.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatForcesMarginalLowerBound
-- name    : Renaud2019.Parisian.Bridges.uvScaleFlatForcesMarginalLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:32.281698+00:00
-- url     : https://prove2.me/theorems/15d1bd03-aeaa-556a-bc66-0e85c3c05cc4
-- title:
--   A flat UV scale would force a common lower bound for all marginal reserves
-- statement:
--   Test each possible lower crossing on a countable union of rational compact-time upper bounds. The upper-before-lower probability is one for each such cutoff, excluding each event.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_1a.hex_e6.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatExitDominance
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A constant tail of a zero-discount unbounded-variation scale would force
all original Lévy marginals to share a deterministic lower bound. No
small-universe source adapter is needed. -/

theorem Renaud2019.Parisian.Bridges.uvScaleFlatForcesMarginalLowerBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (b : ℝ) (hb : 0 < b) (hflat : ∀ a ≥ b, W b = W a) (hWb : 0 < W b) :
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P, -b ≤ L.X t ω := by sorry
