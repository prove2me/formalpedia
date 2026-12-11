-- Prove2me | solution 1 for HodgeBraessCore.sherman_morrison_screening_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:56:52.041008+00:00
-- url     : https://prove2.me/submissions/cb6b4d80-c6ab-4f24-9453-34580709c9e5

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ
import Theorems.hex_f4.hex_5f.Thm_HodgeBraessCore_sq_nonneg

open HodgeBraessCore

theorem solution (a u : Int) (ha : 0 < a) :
    (a + u * u) * (1 * (a + u * u) - u * u) = a * (a + u * u) ∧
    0 ≤ u * u * (a + u * u) := by
  constructor
  · rw [Int.one_mul]
    have : a + u * u - u * u = a := by omega
    rw [this, Int.mul_comm]
  · have hu : 0 ≤ u * u := sq_nonneg u
    exact Int.mul_nonneg hu (by omega)
