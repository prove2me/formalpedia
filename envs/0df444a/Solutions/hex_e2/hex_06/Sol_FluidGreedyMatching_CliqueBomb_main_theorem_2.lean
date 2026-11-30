-- Prove2me | solution 2 for FluidGreedyMatching.CliqueBomb.main_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:04:30.740047+00:00
-- url     : https://prove2.me/submissions/9b635876-9aed-48ae-96fd-0eb2218edd39

import Mathlib
import Definitions.hex_47.hex_5e.Def_FluidGreedyMatching_CliqueBomb_DoubleBomb
import Definitions.hex_5e.hex_ad.Def_FluidGreedyMatching_CliqueBomb_ExactConstant
import Theorems.hex_5d.hex_1c.Thm_FluidGreedyMatching_CliqueBomb_fl_limits
import Theorems.hex_cc.hex_2e.Thm_FluidGreedyMatching_CliqueBomb_fl_bomb_limit
import Theorems.hex_0a.hex_a3.Thm_FluidGreedyMatching_CliqueBomb_fl_rho_lt
import Theorems.hex_2c.hex_16.Thm_FluidGreedyMatching_CliqueBomb_fl_approx_le
import Theorems.hex_d7.hex_a7.Thm_FluidGreedyMatching_CliqueBomb_fl_matching_number

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb

theorem solution :
    IntegrableOn exactIntegrand (Set.Ici (1 : ℝ)) volume ∧
    Tendsto (bombRatio 1 true) atTop (𝓝 rho) ∧
    rho < (6569 : ℝ) / 10000 ∧
    approximationRatio ≤ (6569 : ℝ) / 10000 := by
  refine ⟨fl_limits.1, fl_bomb_limit, fl_rho_lt, ?_⟩
  have hle : ∀ n : ℕ, approximationRatio ≤ bombRatio 1 true n := by
    intro n
    unfold bombRatio
    apply fl_approx_le
    rw [fl_matching_number]
    omega
  have : approximationRatio ≤ rho := ge_of_tendsto' fl_bomb_limit hle
  linarith [fl_rho_lt]
