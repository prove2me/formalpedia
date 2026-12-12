-- Prove2me | solution 1 for NoncommutativeTraceGeometry.halmos_2x2_exact_alt_ratio_and_angle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:16:52.248847+00:00
-- url     : https://prove2.me/submissions/5194ad64-c78c-4e53-9b09-9b070709f631

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (P Q pR qR c s : Int)
    (hP : pR ^ 2 = P) (hQ : qR ^ 2 = Q) :
    s * (P * c + Q * (s - c)) - (pR + qR) ^ 2 * (c * (s - c))
      = (pR * c - qR * (s - c)) ^ 2 ∧
    (pR + qR) ^ 2 * (c * (s - c)) ≤ s * (P * c + Q * (s - c)) := by
  have hid :
      s * (P * c + Q * (s - c)) - (pR + qR) ^ 2 * (c * (s - c))
        = (pR * c - qR * (s - c)) ^ 2 := by
    rw [← hP, ← hQ]
    grind
  have hsq : 0 ≤ (pR * c - qR * (s - c)) ^ 2 := sq_nonneg (pR * c - qR * (s - c))
  exact ⟨hid, by omega⟩
