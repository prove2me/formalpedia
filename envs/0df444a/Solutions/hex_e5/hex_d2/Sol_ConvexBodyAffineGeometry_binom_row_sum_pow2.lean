-- Prove2me | solution 1 for ConvexBodyAffineGeometry.binom_row_sum_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:48:02.959326+00:00
-- url     : https://prove2.me/submissions/b3183e96-f73d-4900-9771-ca33db69e4b6

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_8a.hex_70.Thm_ConvexBodyAffineGeometry_binomPrefix_succ_row
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym

open ConvexBodyAffineGeometry

theorem solution : ∀ n : Nat, binomPrefix n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    rw [binomPrefix_succ_row]
    simp only [binomPrefix]
    have hgt := binom_pascal_sym.2.2.1 n (n + 1) (by omega)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    omega
