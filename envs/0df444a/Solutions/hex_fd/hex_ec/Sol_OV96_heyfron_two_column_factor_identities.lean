-- Prove2me | solution 1 for OV96.heyfron_two_column_factor_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:17:18.838092+00:00
-- url     : https://prove2.me/submissions/74155af5-e9e6-4d43-adbc-7e8dfdadb58f

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Mathlib.Tactic.Ring

open OV96

theorem solution (n : Int) :
    (n * (n - 3) * (2 * (n - 1)) = 2 * n * ((n - 3) * (n - 1))) ∧
    (n * (n - 1) - 2 * n * (n - 2) + n * (n - 3) = 0) ∧
    (n + (n - 4) = 2 * (n - 2)) := by
  refine ⟨by ring, by ring, by ring⟩
