-- Prove2me | solution 2 for WindTurbineReversalV2.reversal_immunity_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:22:46.706384+00:00
-- url     : https://prove2.me/submissions/368046b9-5ecb-4773-9b5f-1a01f72d9a1e

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (lo hi : Int) (hle : lo ≤ hi) :
    ((∀ g : Int, lo ≤ g → g ≤ hi → 0 < g) ↔ 0 < lo) ∧
    ((∀ g : Int, lo ≤ g → g ≤ hi → g < 0) ↔ hi < 0) ∧
    ((∃ g : Int, lo ≤ g ∧ g ≤ hi ∧ g < 0) ↔ lo < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; exact h lo (by omega) hle
    · intro h g hg1 _; omega
  · constructor
    · intro h; exact h hi hle (by omega)
    · intro h g _ hg2; omega
  · constructor
    · rintro ⟨g, hg1, _, hg3⟩; omega
    · intro h; exact ⟨lo, by omega, hle, h⟩
