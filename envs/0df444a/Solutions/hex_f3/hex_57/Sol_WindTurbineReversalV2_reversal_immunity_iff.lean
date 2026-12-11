-- Prove2me | solution 1 for WindTurbineReversalV2.reversal_immunity_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:10:47.526069+00:00
-- url     : https://prove2.me/submissions/d0ab7601-0e54-4b2a-b2de-928442e19957

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Mathlib.Tactic

open WindTurbineReversalV2

theorem solution (lo hi : Int) (hle : lo ≤ hi) :
    ((∀ g : Int, lo ≤ g → g ≤ hi → 0 < g) ↔ 0 < lo) ∧
    ((∀ g : Int, lo ≤ g → g ≤ hi → g < 0) ↔ hi < 0) ∧
    ((∃ g : Int, lo ≤ g ∧ g ≤ hi ∧ g < 0) ↔ lo < 0) := by
  refine ⟨⟨fun h => h lo le_rfl hle, fun h g hg _ => by omega⟩,
    ⟨fun h => h hi hle le_rfl, fun h g _ hg => by omega⟩,
    ⟨fun ⟨g, h1, _, h3⟩ => by omega, fun h => ⟨lo, le_rfl, hle, h⟩⟩⟩
