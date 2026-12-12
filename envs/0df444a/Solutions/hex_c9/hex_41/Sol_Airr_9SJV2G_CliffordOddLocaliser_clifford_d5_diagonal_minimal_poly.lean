-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_minimal_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:42:05.870669+00:00
-- url     : https://prove2.me/submissions/821e6356-77cb-4e54-8f51-7ae8135a451f

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    let L2 := mat16MulI d5L0Int d5L0Int
    let Q  := fun r c => L2 r c - 2 * d5L0Int r c - (if r = c then 15 else 0)
    ∀ r c : Fin 16, mat16MulI Q (mat16ShiftI d5L0Int (-1)) r c = 0 := by
  decide
