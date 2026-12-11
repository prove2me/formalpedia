-- Prove2me | solution 1 for NazarovShcheglovaSharp.T36_n3_quadratic_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:26:52.479613+00:00
-- url     : https://prove2.me/submissions/90e39b12-c3f3-4233-9862-57cb9761d7a7

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B
import Theorems.hex_1f.hex_e9.Thm_NazarovShcheglovaSharp_T35_n3_quadratic_sos
import Theorems.hex_e9.hex_dd.Thm_NazarovShcheglovaSharp_sq_nonneg

open NazarovShcheglovaSharp

theorem solution (x D : Int) (hD : 0 < D) :
    0 < 34 * (D * D) - 128 * (D * x) + 138 * (x * x) := by
  have hsos := T35_n3_quadratic_sos x D
  have h1 : 0 ≤ (138 * x - 64 * D) * (138 * x - 64 * D) := sq_nonneg _
  have h2 : 0 < 596 * (D * D) := Int.mul_pos (by omega) (Int.mul_pos hD hD)
  omega
