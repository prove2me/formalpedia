-- Prove2me | Theorems.hex_44.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_step
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_replay_step
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:37:19.853562+00:00
-- url     : https://prove2.me/theorems/4462f668-ddc3-54d5-9585-db038166b6d7
-- title:
--   A replay draw and the independent remaining tape
-- statement:
--   One adaptive replay step is measurable and returns a uniform draw independent of the remaining tape. Its gap consumption count is measurable.

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_replay_step (q : ℝ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) => adaptiveStep q p.1 p.2) ∧
    (∀ k, Measurable (gapStepConsumed q k)) ∧
    (∀ k, 0 < q → q < 1 → Measure.map (adaptiveStep q k) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw) := by sorry
