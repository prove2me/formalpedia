-- Prove2me | solution 2 for SpatialStringTensionCerts.one_le_pow_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:06:55.056296+00:00
-- url     : https://prove2.me/submissions/b3c68859-af10-4791-96e0-11c9e61249ac

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (M r : Nat) (hM : 1 ≤ M) : 1 ≤ M ^ r := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih => exact Nat.mul_le_mul ih hM
