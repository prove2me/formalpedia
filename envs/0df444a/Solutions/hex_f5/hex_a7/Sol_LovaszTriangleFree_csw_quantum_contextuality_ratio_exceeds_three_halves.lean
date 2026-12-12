-- Prove2me | solution 1 for LovaszTriangleFree.csw_quantum_contextuality_ratio_exceeds_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:47:13.54552+00:00
-- url     : https://prove2.me/submissions/16cffee8-a05d-469c-b4cd-f65e629c3b16

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (p q : Nat) (hgt : 3 * q < p) :
    3 * (2 * q) < 2 * p := by
  omega
