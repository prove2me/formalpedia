-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm27_chiral_c3_strict_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:25:11.229653+00:00
-- url     : https://prove2.me/submissions/db8b03e9-504a-4921-9303-c3e8fc61b8f3

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < 9 * u ^ 4 - 5 * u ^ 2 * D ^ 2 - 6 * u * D ^ 3 + 6 * D ^ 4 ∧
    18 * u ^ 3 < (3 * D + 5 * u) * D ^ 2 := by
  have hD : 0 < D := by omega
  have hu2 : 0 < u * u := int_mul_pos hu hu
  have hu3 : 0 < (u * u) * u := int_mul_pos hu2 hu
  have hu4 : 0 < (u * u) * (u * u) := int_mul_pos hu2 hu2
  have hD2 : 0 < D * D := int_mul_pos hD hD
  have hD3 : 0 < (D * D) * D := int_mul_pos hD2 hD
  have hD4 : 0 < (D * D) * (D * D) := int_mul_pos hD2 hD2
  have h1 : 0 ≤ (D - 4 * u) * ((D * D) * D) := int_mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ ((D * D) - 16 * (u * u)) * (D * D) := by
    have hD2_16u2 : 0 ≤ (D - 4 * u) * (D + 4 * u) := int_mul_nonneg (by omega) (by omega)
    have heq : D * D - 16 * (u * u) = (D - 4 * u) * (D + 4 * u) := by grind
    exact int_mul_nonneg (by omega) (by omega)
  have hrew : 9 * u ^ 4 - 5 * u ^ 2 * D ^ 2 - 6 * u * D ^ 3 + 6 * D ^ 4 =
      9 * ((u * u) * (u * u))
      + 2 * ((D - 4 * u) * ((D * D) * D))
      + (D * D - 16 * (u * u)) * (D * D)
      + 11 * ((u * u) * (D * D))
      + 3 * ((D * D) * (D * D))
      + 2 * (u * ((D * D) * D)) := by grind
  have h3 : 0 < (u * u) * (D * D) := int_mul_pos hu2 hD2
  have h4 : 0 < u * ((D * D) * D) := int_mul_pos hu hD3
  have htr : (3 * D + 5 * u) * D ^ 2 - 18 * u ^ 3 =
      3 * ((D * D - 16 * (u * u)) * D) + 48 * ((u * u) * (D - 4 * u))
      + 5 * (u * (D * D)) + 174 * ((u * u) * u) := by grind
  have htr1 : 0 ≤ (D * D - 16 * (u * u)) * D := by
    have hD2_16u2 : 0 ≤ (D - 4 * u) * (D + 4 * u) := int_mul_nonneg (by omega) (by omega)
    have heq : D * D - 16 * (u * u) = (D - 4 * u) * (D + 4 * u) := by grind
    exact int_mul_nonneg (by omega) (by omega)
  have htr2 : 0 ≤ (u * u) * (D - 4 * u) := int_mul_nonneg (by omega) (by omega)
  have htr3 : 0 < u * (D * D) := int_mul_pos hu hD2
  exact ⟨by omega, by omega⟩
