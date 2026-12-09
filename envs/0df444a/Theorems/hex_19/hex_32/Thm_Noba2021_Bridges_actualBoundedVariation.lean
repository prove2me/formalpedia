-- Prove2me | Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
-- name    : Noba2021.Bridges.actualBoundedVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:24:26.060096+00:00
-- url     : https://prove2.me/theorems/19324006-f96c-5659-bdf0-e6b20eb3d79d
-- title:
--   Exact bounded-variation classification for the benchmark
-- statement:
--   The benchmark Gaussian variance and small-jump moment characterize almost-sure local bounded variation of the actual reserve input.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_a5.hex_7c.Thm_Kyprianou_Ch02_levyBoundedVariationSufficiencyV1
import Theorems.hex_6f.hex_36.Thm_Kyprianou_Ch02_levyBVForcesFirstJumpMomentV1
import Theorems.hex_e5.hex_78.Thm_Kyprianou_Ch02_levyBVForcesZeroGaussianV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualBoundedVariation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) :
    BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ := by sorry
