-- Prove2me | solution 1 for PauliWeylQuantumRicci.bochner_4cycle_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:16:22.623549+00:00
-- url     : https://prove2.me/submissions/31086d98-ef1f-4715-8822-865fdd382ac9

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (u1u u1v v1v u2u u2v v2v : Int) :
    2 * ((u1u - u1v) + (v2v - u2v)) + ((u2u - u1u) + (v1v - v2v)) =
    (u1u - 2 * u1v + v1v) + (u2u - 2 * u2v + v2v) := by
  grind
