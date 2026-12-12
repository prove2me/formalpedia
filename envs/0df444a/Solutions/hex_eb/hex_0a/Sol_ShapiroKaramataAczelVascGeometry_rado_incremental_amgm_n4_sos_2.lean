-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n4_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:06:17.34647+00:00
-- url     : https://prove2.me/submissions/200fd04a-9787-4b48-ab55-ab550de2dc6b

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (W T : Int) (hW : 0 < W) (hT : 0 < T) :
    W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) ∧
    4 * T ^ 3 * W ≤ W ^ 4 + 3 * T ^ 4 ∧
    (W ^ 4 + 3 * T ^ 4 = 4 * T ^ 3 * W ↔ W = T) := by
  have hid : W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) := by grind
  have hWT : 0 < W * T := Int.mul_pos hW hT
  have hfac : 0 < W ^ 2 + 2 * W * T + 3 * T ^ 2 := by
    have h2 : 2 * W * T = 2 * (W * T) := by grind
    have := sq_nonneg_int W; have := sq_nonneg_int T; omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (W - T)) (by omega : 0 ≤ W ^ 2 + 2 * W * T + 3 * T ^ 2)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (W - T) ^ 2 = 0 := by
      by_cases h0 : (W - T) ^ 2 = 0
      · exact h0
      · have hp : 0 < (W - T) ^ 2 := by have := sq_nonneg_int (W - T); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq; subst heq; grind
