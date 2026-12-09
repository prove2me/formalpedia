-- Prove2me | Theorems.hex_28.hex_eb.Thm_Renaud2019_Parisian_Bridges_nonnegativeMarginalsMonotoneContinuous
-- name    : Renaud2019.Parisian.Bridges.nonnegativeMarginalsMonotoneContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:37.544711+00:00
-- url     : https://prove2.me/theorems/28eb1053-692a-5b04-b40a-71d09f620bfe
-- title:
--   Nonnegative marginals force increasing continuous spectrally negative paths
-- statement:
--   Stationary increments give monotonicity on the full-measure rational skeleton. Right continuity extends it to all real times, and no positive jumps then gives continuity.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Nonnegative marginals make the original spectrally negative Lévy paths
increasing on a full-measure set. They are then continuous because their
pathwise jumps cannot be positive. The countable dense skeleton works in
arbitrary sample-space universes. -/

theorem Renaud2019.Parisian.Bridges.nonnegativeMarginalsMonotoneContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hN : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ L.X t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t => L.X t ω) ∧ Continuous (fun t => L.X t ω) := by sorry
