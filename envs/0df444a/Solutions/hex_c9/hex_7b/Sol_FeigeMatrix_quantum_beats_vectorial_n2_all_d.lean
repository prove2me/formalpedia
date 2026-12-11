-- Prove2me | solution 1 for FeigeMatrix.quantum_beats_vectorial_n2_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:26:03.772383+00:00
-- url     : https://prove2.me/submissions/221a2453-e086-436e-ae30-d04aaf6b7234

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d : Nat) (hd : 2 <= d) :
    1 < d := by
  omega
