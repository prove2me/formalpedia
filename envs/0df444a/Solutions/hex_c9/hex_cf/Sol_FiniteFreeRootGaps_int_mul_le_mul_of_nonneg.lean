-- Prove2me | solution 1 for FiniteFreeRootGaps.int_mul_le_mul_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:13:33.360642+00:00
-- url     : https://prove2.me/submissions/94ab2570-7c34-47da-9109-8dd5aa758f22

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  exact Int.le_trans h1 h2
