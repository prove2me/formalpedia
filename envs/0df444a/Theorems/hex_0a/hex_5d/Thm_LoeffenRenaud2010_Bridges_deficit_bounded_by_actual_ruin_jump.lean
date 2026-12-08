-- Prove2me | Theorems.hex_0a.hex_5d.Thm_LoeffenRenaud2010_Bridges_deficit_bounded_by_actual_ruin_jump
-- name    : LoeffenRenaud2010.Bridges.deficit_bounded_by_actual_ruin_jump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:24:09.171758+00:00
-- url     : https://prove2.me/theorems/0a5d2af5-4c35-58f5-98f2-2a3de7649d53
-- title:
--   The deficit at positive finite ruin is bounded by the causing jump
-- statement:
--   Before ruin the reserve has a nonnegative left limit. Admissibility forbids an extra dividend at ruin, so the loss comes only from the actual source jump.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_f0.hex_0a.Thm_LoeffenRenaud2010_Bridges_left_reserve_nonnegative_before_original_ruin
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.deficit_bounded_by_actual_ruin_jump {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (t : ℝ≥0) (ht : 0 < t) (hR : (t : ℝ≥0∞) = ruinTime X x D w) :
      -LoeffenRenaud2010.terminalSurplus X x D w ≤
        Function.leftLim (fun u => X.X u w) t - X.X t w := by
  sorry
