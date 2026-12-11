-- Prove2me | solution 1 for WignerMomentMagic.sumPow3_iabs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:56:23.14834+00:00
-- url     : https://prove2.me/submissions/707a567a-9b65-406e-af2c-065b8a4d2a1f

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg

open WignerMomentMagic

theorem solution (xs : List Int) : 0 ≤ sumPow 3 (xs.map iabs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, sumPow, ipowInt, Int.mul_one, iabs]
    have hx : 0 ≤ (if x < 0 then -x else x) := by
      cases Int.decLt x 0 with
      | isTrue h => simp only [h, ↓reduceIte]; omega
      | isFalse h => simp only [h, ↓reduceIte]; omega
    have hp := Int.mul_nonneg hx (sq_nonneg (if x < 0 then -x else x))
    omega
