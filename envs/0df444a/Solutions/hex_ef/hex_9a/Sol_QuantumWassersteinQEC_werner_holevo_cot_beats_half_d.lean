-- Prove2me | solution 1 for QuantumWassersteinQEC.werner_holevo_cot_beats_half_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:53:32.398925+00:00
-- url     : https://prove2.me/submissions/bbe8856a-ffa5-4220-a029-f487d8bd1269

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    4 * 3 > 3 * 3 ∧ 2 > 1 ∧ 16 * (4 * 5) > 5 * 5 := by
  decide
