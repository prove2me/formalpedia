-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.even_n_capacity_strict_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:38:19.731603+00:00
-- url     : https://prove2.me/submissions/fcc96be6-88dc-4a1a-ba08-90969eddcd34

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (k : Nat) (hk : k ≥ 1) :
    2 * ((2 * k - 1) / 2) < 2 * ((2 * k) / 2) := by
  omega
