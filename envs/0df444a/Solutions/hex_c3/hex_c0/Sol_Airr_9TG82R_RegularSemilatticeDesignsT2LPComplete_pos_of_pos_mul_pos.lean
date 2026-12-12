-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.pos_of_pos_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:21:04.425371+00:00
-- url     : https://prove2.me/submissions/040ce483-e836-4d7d-b09e-bec0d0f81387

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  cases Int.decLt 0 b with
  | isTrue hb => exact hb
  | isFalse hnot =>
    exfalso
    have hle : b ≤ 0 := by omega
    have hmul : a * b ≤ 0 := by
      have := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ a)
      simpa using this
    omega
