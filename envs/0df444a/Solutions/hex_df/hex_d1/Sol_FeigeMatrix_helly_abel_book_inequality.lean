-- Prove2me | solution 1 for FeigeMatrix.helly_abel_book_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:26:20.467172+00:00
-- url     : https://prove2.me/submissions/58798b59-53b7-4811-920e-346d5914f6aa

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (N a b : Int)
    (ha0 : 0 <= a) (haN : a <= N) (hb0 : 0 <= b) (hbN : b <= N) :
    0 <= N * N + a * b - a * a - b * b := by
  by_cases h : b <= a
  · have h1 : 0 <= N * N - a * a := by
      have hsub : 0 <= N - a := by omega
      have hadd : 0 <= N + a := by omega
      have hmul : 0 <= (N - a) * (N + a) := Int.mul_nonneg hsub hadd
      have hexp : (N - a) * (N + a) = N * N - a * a := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        have hcomm : a * N = N * a := Int.mul_comm a N
        omega
      omega
    have h2 : 0 <= b * (a - b) := Int.mul_nonneg hb0 (by omega)
    have hexp2 : b * (a - b) = a * b - b * b := by
      rw [Int.mul_sub, Int.mul_comm b a]
    omega
  · have hba : a <= b := by omega
    have h1 : 0 <= N * N - b * b := by
      have hsub : 0 <= N - b := by omega
      have hadd : 0 <= N + b := by omega
      have hmul : 0 <= (N - b) * (N + b) := Int.mul_nonneg hsub hadd
      have hexp : (N - b) * (N + b) = N * N - b * b := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        have hcomm : b * N = N * b := Int.mul_comm b N
        omega
      omega
    have h2 : 0 <= a * (b - a) := Int.mul_nonneg ha0 (by omega)
    have hexp2 : a * (b - a) = a * b - a * a := by
      rw [Int.mul_sub]
    omega
