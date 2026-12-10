-- Prove2me | solution 1 for Immanant3CycleRG.Bk_factor_exact_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:02:01.031647+00:00
-- url     : https://prove2.me/submissions/a35f39d3-fafa-4d39-842c-2573dd5d4372

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (S N w t delta : Int)
    (hw : 1 ≤ w) (ht1 : 1 ≤ t) (htw : t ≤ w) (hS : 4 * w ≤ S)
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hN : 8 * N = S * S - 1 + 16 * t) :
    0 < 8 * N * (N - 1) - S * S * (N - delta) ∧
    S * S * (8 * N * (N - 1) - S * S * (N - delta)) ≤ 24 * w * (8 * N * (N - 1)) := by
  have hS4 : 4 ≤ S := by omega
  have hS2_ge : 16 ≤ S * S := Int.mul_le_mul hS4 hS4 (by decide) (by omega)
  have hN_pos : 2 ≤ N := by omega
  have hdiff : 8 * N * (N - 1) - S * S * (N - delta) = N * (16 * t - 9) + delta * (S * S) := by
    have h1 : 8 * N * (N - 1) = (S * S - 1 + 16 * t) * (N - 1) := by rw [hN]
    rw [h1, Int.mul_sub (S * S) N delta, Int.mul_sub (S * S - 1 + 16 * t) N 1,
        Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
    have hc1 : 16 * t * N = N * (16 * t) := Int.mul_comm _ _
    have hc2 : S * S * delta = delta * (S * S) := Int.mul_comm _ _
    have hc3 : N * (16 * t - 9) = N * (16 * t) - 9 * N := by
      rw [Int.mul_sub, Int.mul_comm N 9]
    rw [hc1, hc2, hc3]
    omega
  rw [hdiff]
  have ht_pos : 7 ≤ 16 * t - 9 := by omega
  have hN_t : 0 < N * (16 * t - 9) := Int.mul_pos (by omega) (by omega)
  have hdel_S2 : 0 ≤ delta * (S * S) := Int.mul_nonneg hd0 (by omega)
  refine ⟨by omega, ?_⟩
  have h8Nm1 : S * S ≤ 8 * (N - 1) := by omega
  have hdelta_le_8N : delta * (S * S) ≤ 8 * N := by
    have h1 : delta * (S * S) ≤ 1 * (S * S) := Int.mul_le_mul_of_nonneg_right hd1 (by omega)
    omega
  have h16t_le : N * (16 * t - 9) ≤ N * (16 * w) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hsum_le : N * (16 * t - 9) + delta * (S * S) ≤ 24 * w * N := by
    have h8Nw : 8 * N ≤ 8 * w * N := by
      have h1 : (8 : Int) ≤ 8 * w := by omega
      exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have h16wN : N * (16 * w) = 16 * w * N := Int.mul_comm N (16 * w)
    have hadd : 16 * w * N + 8 * w * N = 24 * w * N := by
      rw [← Int.add_mul (16 * w) (8 * w) N]
      have h24 : 16 * w + 8 * w = 24 * w := by omega
      rw [h24]
    omega
  have hmul1 : S * S * (N * (16 * t - 9) + delta * (S * S)) ≤ S * S * (24 * w * N) :=
    Int.mul_le_mul_of_nonneg_left hsum_le (by omega)
  have h24wN_nn : 0 ≤ 24 * w * N := Int.mul_nonneg (by omega) (by omega)
  have hmul2 : S * S * (24 * w * N) ≤ (8 * (N - 1)) * (24 * w * N) :=
    Int.mul_le_mul_of_nonneg_right h8Nm1 h24wN_nn
  have hrearr : (8 * (N - 1)) * (24 * w * N) = 24 * w * (8 * N * (N - 1)) := by
    rw [Int.mul_comm (8 * (N - 1)) (24 * w * N), Int.mul_assoc (24 * w) N (8 * (N - 1))]
    congr 1
    rw [← Int.mul_assoc N 8 (N - 1), Int.mul_comm N 8]
  omega
