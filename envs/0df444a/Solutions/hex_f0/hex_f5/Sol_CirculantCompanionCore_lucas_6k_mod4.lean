-- Prove2me | solution 1 for CirculantCompanionCore.lucas_6k_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:40:43.862972+00:00
-- url     : https://prove2.me/submissions/73b5d3c3-18ec-4171-a829-edbe87450ee8

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6
import Theorems.hex_69.hex_b5.Thm_CirculantCompanionCore_lucas_mod4_step

open CirculantCompanionCore

theorem solution (k : Nat) :
    lucas (6 * k) % 4 = 2 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 6 * (m + 1) = 6 * m + 6 := by omega
    rw [h1, lucas_mod4_step, ih]
