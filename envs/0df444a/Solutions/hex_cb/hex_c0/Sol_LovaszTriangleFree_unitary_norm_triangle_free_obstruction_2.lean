-- Prove2me | solution 2 for LovaszTriangleFree.unitary_norm_triangle_free_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:43:28.499781+00:00
-- url     : https://prove2.me/submissions/c7a368d5-c420-458d-a4e9-ffa50889d611

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (q : Nat) (hq : q % 3 = 1) :
    (q + 1) % 3 = 2 ∧ ¬ (3 ∣ (q + 1)) := by
  omega
