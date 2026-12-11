-- Prove2me | Theorems.hex_1f.hex_a8.Thm_Mata2024_Bridges_canonicalLegAllOrder
-- name    : Mata2024.Bridges.canonicalLegAllOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:12:53.367118+00:00
-- url     : https://prove2.me/theorems/1fa8fd83-03ac-578a-9178-6e62b241212c
-- title:
--   Cash and reserve order for all starting positions and eligible widths
-- statement:
--   Cash and reserve order for all starting positions and eligible widths. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalLegAllOrder (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x y : ℝ) (hb : 0 ≤ b) (hxy : x ≤ y) :
    let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
    let l (z : ℝ) (t : ℝ≥0) := if 0 < b then Lst (G z) b (t : ℝ)
      else (variationOnFromTo Y univ 0 t+Y t)/2+max z 0
    let r (z : ℝ) (t : ℝ≥0) := if 0 < b then Rst (G z) b (t : ℝ)
      else (variationOnFromTo Y univ 0 t-Y t)/2+max (-z) 0
    ∀ t : ℝ≥0, l x t ≤ l y t ∧ r y t ≤ r x t ∧
      x+Y t-l x t+r x t ≤ y+Y t-l y t+r y t := by sorry
