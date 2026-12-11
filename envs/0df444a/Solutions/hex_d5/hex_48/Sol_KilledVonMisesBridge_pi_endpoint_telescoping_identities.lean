-- Prove2me | solution 1 for KilledVonMisesBridge.pi_endpoint_telescoping_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:09:34.12608+00:00
-- url     : https://prove2.me/submissions/5879dc9b-15d4-4dba-8aa8-e95481d716ed

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (m : Rat) :
    (m * (m + 1) - (m + 1) * m = 0) ∧
    (m * (m + 1) * (m * m - (m + 1) * (m + 1)) = -m * (m + 1) * (2 * m + 1)) ∧
    ((2 * m + 1) * (2 * m + 1) * (2 * m + 1) - (2 * m + 1) = 4 * m * (m + 1) * (2 * m + 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind
