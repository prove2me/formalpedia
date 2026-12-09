-- Prove2me | solution 1 for StabilizerChromaticChasm.rm24_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:49:43.879254+00:00
-- url     : https://prove2.me/submissions/37e95ff6-27fc-41be-ac24-a463a52bbde3

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution :
    (1 + 35 + 840 + 120 + 28 : Int) = 1024 ∧
    (1 * 435 + 35 * 51 + 840 * 3 + 120 * (-29) + 28 * (-45) : Int) = 0 ∧
    (1 * 435 * 435 + 35 * 51 * 51 + 840 * 3 * 3 + 120 * (-29) * (-29) + 28 * (-45) * (-45) : Int)
      = 1024 * 435 := by
  decide
