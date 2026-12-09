-- Prove2me | solution 2 for Airr_9TJVTH.ym222_d4_z4_combinatorial_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:00:59.254509+00:00
-- url     : https://prove2.me/submissions/fbbff9bc-fe50-440d-bb3b-1e0bf025f840

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution :
    (4 * (6 - 1) = 20) ∧
    (1 + 4 * (6 - 1) = 21) ∧
    (3 * (8 - 1) = 21) ∧
    (1 + 3 * (8 - 1) = 22) ∧
    (48 = 2 * (4 * 3 * 2)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
