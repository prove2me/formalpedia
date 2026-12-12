-- Prove2me | solution 2 for LovaszTriangleFree.unitary_norm_weil_threshold_q_ge_15
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:46:06.030968+00:00
-- url     : https://prove2.me/submissions/a0542052-987e-44c4-9855-71a38555444e

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (q : Nat) (hq : 15 ≤ q) :
    16 * q < (q + 1) * (q + 1) := by
  have h1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by grind
  have h2 : 15 * q ≤ q * q := Nat.mul_le_mul_right q hq
  omega
