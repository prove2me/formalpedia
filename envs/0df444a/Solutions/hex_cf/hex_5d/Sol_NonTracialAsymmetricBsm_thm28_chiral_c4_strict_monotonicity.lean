-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm28_chiral_c4_strict_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:25:27.76627+00:00
-- url     : https://prove2.me/submissions/528c18eb-6611-4fbc-adf1-49853338a6c8

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < D ^ 3 - 5 * u * D ^ 2 + 16 * u ^ 2 * D - 8 * u ^ 3 := by
  have hD : 0 < D := by omega
  have hr : 0 ≤ D - 4 * u := by omega
  have hdu : 0 < D - u := by omega
  have hu2 : 0 < u * u := int_mul_pos hu hu
  have hu3 : 0 < (u * u) * u := int_mul_pos hu2 hu
  have h1 : 0 ≤ (D - 4 * u) * (D - u) * D := int_mul_nonneg (int_mul_nonneg hr (by omega)) (by omega)
  have h2 : 0 ≤ 12 * ((u * u) * (D - 4 * u)) := by
    have := int_mul_nonneg (by omega : 0 ≤ u * u) hr; omega
  have hrew : D ^ 3 - 5 * u * D ^ 2 + 16 * u ^ 2 * D - 8 * u ^ 3 =
      ((D - 4 * u) * (D - u)) * D + 12 * ((u * u) * (D - 4 * u)) + 40 * ((u * u) * u) := by grind
  omega
