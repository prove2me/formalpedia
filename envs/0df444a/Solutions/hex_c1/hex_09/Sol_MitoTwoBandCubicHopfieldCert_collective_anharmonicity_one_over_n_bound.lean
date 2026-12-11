-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.collective_anharmonicity_one_over_n_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:25:57.959566+00:00
-- url     : https://prove2.me/submissions/2f395a83-1266-4e58-9c67-84674d0338da

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_7e.hex_bb.Thm_MitoTwoBandCubicHopfieldCert_int_sq_nonneg

open MitoTwoBandCubicHopfieldCert

theorem solution
    (w1 w2 W D1 D2 Dmax N1 N2 Nmin : Int)
    (hw1 : 0 <= w1) (hw2 : 0 <= w2) (hsum : w1 + w2 <= W)
    (hD1 : 0 <= D1) (_hD2 : 0 <= D2) (hD1m : D1 <= Dmax) (hD2m : D2 <= Dmax)
    (hNmin : 0 < Nmin) (hN1 : Nmin <= N1) (hN2 : Nmin <= N2) :
    (w1 * w1 * D1 * N2 + w2 * w2 * D2 * N1) * Nmin <= Dmax * (W * W) * N1 * N2 := by
  have hN1pos : 0 < N1 := by omega
  have hN2pos : 0 < N2 := by omega
  have hDmax : 0 <= Dmax := by omega
  have h1 : w1 * w1 * D1 * N2 * Nmin <= w1 * w1 * Dmax * N1 * N2 := by
    have a1 : D1 * Nmin <= Dmax * N1 := by
      have s1 : D1 * Nmin <= Dmax * Nmin := Int.mul_le_mul_of_nonneg_right hD1m (by omega)
      have s2 : Dmax * Nmin <= Dmax * N1 := Int.mul_le_mul_of_nonneg_left hN1 hDmax
      omega
    have hm := Int.mul_le_mul_of_nonneg_left a1 (Int.mul_nonneg (int_sq_nonneg w1) (by omega) : 0 <= w1 * w1 * N2)
    have hL : w1 * w1 * N2 * (D1 * Nmin) = w1 * w1 * D1 * N2 * Nmin := by ac_rfl
    have hR : w1 * w1 * N2 * (Dmax * N1) = w1 * w1 * Dmax * N1 * N2 := by ac_rfl
    omega
  have h2 : w2 * w2 * D2 * N1 * Nmin <= w2 * w2 * Dmax * N1 * N2 := by
    have a2 : D2 * Nmin <= Dmax * N2 := by
      have s1 : D2 * Nmin <= Dmax * Nmin := Int.mul_le_mul_of_nonneg_right hD2m (by omega)
      have s2 : Dmax * Nmin <= Dmax * N2 := Int.mul_le_mul_of_nonneg_left hN2 hDmax
      omega
    have hm := Int.mul_le_mul_of_nonneg_left a2 (Int.mul_nonneg (int_sq_nonneg w2) (by omega) : 0 <= w2 * w2 * N1)
    have hL : w2 * w2 * N1 * (D2 * Nmin) = w2 * w2 * D2 * N1 * Nmin := by ac_rfl
    have hR : w2 * w2 * N1 * (Dmax * N2) = w2 * w2 * Dmax * N1 * N2 := by ac_rfl
    omega
  have hsq : w1 * w1 + w2 * w2 <= W * W := by
    have h2w : 0 <= 2 * (w1 * w2) := by
      have := Int.mul_nonneg hw1 hw2
      omega
    have hadd : (w1 + w2) * (w1 + w2) = w1 * w1 + 2 * (w1 * w2) + w2 * w2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm w2 w1]
      omega
    have hW : (w1 + w2) * (w1 + w2) <= W * W := by
      have s1 : (w1 + w2) * (w1 + w2) <= (w1 + w2) * W :=
        Int.mul_le_mul_of_nonneg_left hsum (by omega)
      have s2 : (w1 + w2) * W <= W * W :=
        Int.mul_le_mul_of_nonneg_right hsum (by omega)
      omega
    omega
  have hDpos : 0 <= Dmax * N1 * N2 :=
    Int.mul_nonneg (Int.mul_nonneg hDmax (by omega)) (by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right hsq hDpos
  have hL3 : (w1 * w1 + w2 * w2) * (Dmax * N1 * N2) =
      w1 * w1 * Dmax * N1 * N2 + w2 * w2 * Dmax * N1 * N2 := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc]
  have hR3 : W * W * (Dmax * N1 * N2) = Dmax * (W * W) * N1 * N2 := by ac_rfl
  have hexp : (w1 * w1 * D1 * N2 + w2 * w2 * D2 * N1) * Nmin =
      w1 * w1 * D1 * N2 * Nmin + w2 * w2 * D2 * N1 * Nmin := by
    rw [Int.add_mul]
  omega
