-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.bernoulli_midpoint_kernels_positive_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:21:50.321495+00:00
-- url     : https://prove2.me/submissions/63354bb8-d231-48c7-973b-70c1b5ef062a

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_09.hex_32.Thm_QuadraturePeanoGrussEuler_pow_nonneg_int
import Theorems.hex_02.hex_e9.Thm_QuadraturePeanoGrussEuler_sq_nonneg_int

open QuadraturePeanoGrussEuler

theorem solution (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    let W := p * (q - p);
    let D := (q - 2 * p) ^ 2;
    4 * p ^ 2 - 4 * p * q + q ^ 2 = D ∧
    -(16 * p ^ 4 - 32 * p ^ 3 * q + 16 * p ^ 2 * q ^ 2 - q ^ 4) = D * (4 * W + q ^ 2) ∧
    64 * p ^ 6 - 192 * p ^ 5 * q + 160 * p ^ 4 * q ^ 2 - 32 * p ^ 2 * q ^ 4 + 3 * q ^ 6
      = D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) ∧
    -(768 * p ^ 8 - 3072 * p ^ 7 * q + 3584 * p ^ 6 * q ^ 2 - 1792 * p ^ 4 * q ^ 4
      + 512 * p ^ 2 * q ^ 6 - 51 * q ^ 8)
      = D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6) ∧
    0 ≤ D * (4 * W + q ^ 2) ∧
    0 ≤ D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) ∧
    0 ≤ D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6) := by
  dsimp only
  have hW : 0 ≤ p * (q - p) := Int.mul_nonneg hp0 (by omega)
  have hD : 0 ≤ (q - 2 * p) ^ 2 := sq_nonneg_int _
  have hW2 : 0 ≤ (p * (q - p)) ^ 2 := sq_nonneg_int _
  have hW3 : 0 ≤ (p * (q - p)) ^ 3 := pow_nonneg_int _ hW 3
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg_int q
  have hq4 : 0 ≤ q ^ 4 := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg_int _
  have hq6 : 0 ≤ q ^ 6 := by
    have : q ^ 6 = (q ^ 3) ^ 2 := by grind
    rw [this]; exact sq_nonneg_int _
  have h12Wq2 : 0 ≤ 12 * (p * (q - p)) * q ^ 2 := by
    have : 12 * (p * (q - p)) * q ^ 2 = 12 * (p * (q - p) * q ^ 2) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hW hq2)
  have h304W2q2 : 0 ≤ 304 * (p * (q - p)) ^ 2 * q ^ 2 := by
    have : 304 * (p * (q - p)) ^ 2 * q ^ 2 = 304 * ((p * (q - p)) ^ 2 * q ^ 2) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hW2 hq2)
  have h204Wq4 : 0 ≤ 204 * (p * (q - p)) * q ^ 4 := by
    have : 204 * (p * (q - p)) * q ^ 4 = 204 * (p * (q - p) * q ^ 4) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hW hq4)
  refine ⟨by grind, by grind, by grind, by grind, ?_, ?_, ?_⟩
  · exact Int.mul_nonneg hD (by omega)
  · exact Int.mul_nonneg hD (by omega)
  · exact Int.mul_nonneg hD (by omega)
