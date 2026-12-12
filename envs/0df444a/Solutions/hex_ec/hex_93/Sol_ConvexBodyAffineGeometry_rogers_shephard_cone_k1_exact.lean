-- Prove2me | solution 1 for ConvexBodyAffineGeometry.rogers_shephard_cone_k1_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:49:54.558479+00:00
-- url     : https://prove2.me/submissions/76118c48-adac-4106-9c9b-dc73824d8513

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym
import Theorems.hex_e5.hex_d2.Thm_ConvexBodyAffineGeometry_binom_row_sum_pow2
import Theorems.hex_e0.hex_a6.Thm_ConvexBodyAffineGeometry_rogers_shephard_band_recurrence

open ConvexBodyAffineGeometry

theorem solution (d : Nat) :
    rsBand (d + 1) 1 + 2 = 2 ^ (d + 2) := by
  have hrec := rogers_shephard_band_recurrence (d + 1) 0 (by omega)
  have h01 : (0 : Nat) + 1 = 1 := rfl
  have h0 : rsBand (d + 1) 0 = 2 ^ (d + 1) := by
    simp only [rsBand, ↓reduceIte]
    exact binom_row_sum_pow2 (d + 1)
  have hc : choose (d + 1 + 0) 0 = 1 := binom_pascal_sym.1 (d + 1)
  have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  rw [h01, h0, hc] at hrec
  omega
