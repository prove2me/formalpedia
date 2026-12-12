-- Prove2me | solution 1 for LovaszTriangleFree.unitary_norm_triangle_free_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:40:23.066549+00:00
-- url     : https://prove2.me/submissions/60f9e8fa-35a2-4996-b580-6eb8015aa1a3

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (q : Nat) (hq : q % 3 = 1) :
    (q + 1) % 3 = 2 ∧ ¬ (3 ∣ (q + 1)) := by
  omega
