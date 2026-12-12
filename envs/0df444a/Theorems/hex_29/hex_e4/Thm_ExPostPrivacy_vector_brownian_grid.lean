-- Prove2me | Theorems.hex_29.hex_e4.Thm_ExPostPrivacy_vector_brownian_grid
-- name    : ExPostPrivacy.vector_brownian_grid
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:32:51.945873+00:00
-- url     : https://prove2.me/theorems/29e44cb3-3309-56c2-91ee-5fbd647dda62
-- title:
--   Existence of a vector Brownian process realizing descending schedules
-- statement:
--   For every finite dimension there is a jointly measurable vector Brownian motion with independent standard real Brownian coordinates. For every deterministic nonincreasing schedule of strictly positive times, the resulting sequence law has independent reverse increments and terminal value at each finite horizon, with the prescribed product Gaussian laws. Equal successive times give zero increments.
-- source:
--   Supporting construction for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Section 3 and Appendix B. The grid formulation is an additional textbook exercise.

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem vector_brownian_grid (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : ℝ≥0 → Ω → Vec d),
      VectorBM B μ ∧ ∀ g : Schedule, BrownianPath g (μ.map (fun w n => B (g.t n).toNNReal w)) := by sorry

end ExPostPrivacy
