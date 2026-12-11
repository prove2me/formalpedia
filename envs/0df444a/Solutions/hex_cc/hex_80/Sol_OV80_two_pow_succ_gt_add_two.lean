-- Prove2me | solution 1 for OV80.two_pow_succ_gt_add_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:21:32.864187+00:00
-- url     : https://prove2.me/submissions/73ba8b3a-58e8-4c5e-b858-801ac8ff7d6e

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (k : Nat) (hk : k ≥ 1) : k + 2 < 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hprev : (k' + 1) + 2 < 2 ^ ((k' + 1) + 1) := ih (by omega)
      have hpow : 2 ^ (k' + 1 + 1 + 1) = 2 * 2 ^ (k' + 1 + 1) := by
        rw [Nat.pow_succ']
      omega
