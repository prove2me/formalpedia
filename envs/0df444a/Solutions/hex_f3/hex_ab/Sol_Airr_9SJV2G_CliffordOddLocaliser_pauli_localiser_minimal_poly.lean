-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_minimal_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:37:40.742155+00:00
-- url     : https://prove2.me/submissions/d4a7c601-50a5-4d9d-a993-17a5214fe7bc

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    ∀ r c : Fin 4,
      mat4Mul (mat4Shift pauliL0 (-1)) (mat4Shift pauliL0 3) r c = GInt.zero := by
  decide
