-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.unconditional_discriminant_certificate_at_13_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:10:26.269765+00:00
-- url     : https://prove2.me/submissions/aa836aaf-b295-4191-9226-903546f0f9fc

import Theorems.hex_54.hex_5b.Thm_Airr_801954_SignedHermitianBN_int_add_sq
import Theorems.hex_48.hex_a1.Thm_Airr_801954_SignedHermitianBN_int_mul4
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_65.hex_33.Thm_Airr_801954_SignedHermitianBN_int_sq_nonneg

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (N : Int) (hN : 5246 ≤ N) :
    let D : Int := 10000
    let B_sc : Int := 169 * D + 160 * N
    let fourAC_sc : Int := 43264 * N * (13 * N - 4 * D)
    B_sc ^ 2 < fourAC_sc := by
  dsimp only
  have hk : 0 ≤ N - 5246 := by omega
  let k : Int := N - 5246
  have hN_eq : N = 5246 + k := by omega
  rw [hN_eq, int_pow2_eq]
  have h1 : (169 * 10000 + 160 * (5246 + k)) * (169 * 10000 + 160 * (5246 + k)) =
            (2529360 + 160 * k) * (2529360 + 160 * k) := by
    have a : 169 * 10000 + 160 * (5246 + k) = 2529360 + 160 * k := by omega
    rw [a]
  have h2 : (2529360 + 160 * k) * (2529360 + 160 * k) =
            6397662009600 + 809395200 * k + 25600 * (k * k) := by
    rw [int_add_sq]
    have a : (160 * k) * (160 * k) = 25600 * (k * k) := by rw [int_mul4 160 k 160 k]; omega
    omega
  have h3 : 43264 * (5246 + k) * (13 * (5246 + k) - 4 * 10000) =
            (226962944 + 43264 * k) * (28198 + 13 * k) := by
    have a : 43264 * (5246 + k) = 226962944 + 43264 * k := by omega
    have b : 13 * (5246 + k) - 4 * 10000 = 28198 + 13 * k := by omega
    rw [a, b]
  have h4 : (226962944 + 43264 * k) * (28198 + 13 * k) =
            6399901094912 + 4170476544 * k + 562432 * (k * k) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have a : (43264 * k) * (13 * k) = 562432 * (k * k) := by rw [int_mul4 43264 k 13 k]; omega
    omega
  have hk2 : 0 ≤ k * k := int_sq_nonneg k
  have t1 : 0 ≤ 536832 * (k * k) := Int.mul_nonneg (by decide) hk2
  have t2 : 0 ≤ 3361081344 * k := Int.mul_nonneg (by decide) hk
  omega
