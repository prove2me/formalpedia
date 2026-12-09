-- Prove2me | solution 1 for Airr_9KZSD7.thm41_wilson_mass_gap_contraction_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:32:46.592199+00:00
-- url     : https://prove2.me/submissions/569608ef-8dc6-44c0-9859-2a43673498a3

import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7

theorem solution :
    Nat.beq (8 * 46492045004 + 112 * 7498726079) 1211793680880 = true ∧
    Nat.blt (1211793680880 * 1211793680880) (1469163271888 * 1000000000000) = true ∧
    Nat.blt 999755154843 1000000000000 = true := by
  exact ⟨rfl, rfl, rfl⟩
