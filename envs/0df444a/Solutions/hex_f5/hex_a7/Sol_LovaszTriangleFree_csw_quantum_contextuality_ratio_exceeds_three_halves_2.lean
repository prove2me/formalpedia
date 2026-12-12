-- Prove2me | solution 2 for LovaszTriangleFree.csw_quantum_contextuality_ratio_exceeds_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:47:25.312344+00:00
-- url     : https://prove2.me/submissions/64280565-e988-499a-bb23-b288520e43ba

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

theorem solution (p q : Nat) (hgt : 3 * q < p) :
    3 * (2 * q) < 2 * p := by omega
