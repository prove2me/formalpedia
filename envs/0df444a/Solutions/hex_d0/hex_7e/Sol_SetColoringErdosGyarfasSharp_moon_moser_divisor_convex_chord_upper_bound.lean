-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.moon_moser_divisor_convex_chord_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:36:25.800971+00:00
-- url     : https://prove2.me/submissions/a1b7b6a5-5068-494f-90e0-814f2d1ab443

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_e2.hex_8a.Thm_SetColoringErdosGyarfasSharp_int_mul_nonneg_pure
import Theorems.hex_91.hex_92.Thm_SetColoringErdosGyarfasSharp_int_mul_pos_pure

open SetColoringErdosGyarfasSharp

theorem solution
    (n r1 r2 k1 k2 : Nat) (hr1 : 2 ≤ r1) (hr12 : r1 < r2) (hk2 : 2 ≤ k2)
    (hn1 : n = r1 * k1) (hn2 : n = r2 * k2)
    (lamNum lamDen : Int) (hlamD : 0 < lamDen)
    (hlo : (3 * (r1 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r1 : Int))) * lamDen ≤
           lamNum * ((r1 : Int) * ((n : Int) - 2)))
    (hhi : lamNum * ((r2 : Int) * ((n : Int) - 2)) ≤
           (3 * (r2 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r2 : Int))) * lamDen) :
    let N : Int := (n : Int)
    let R1 : Int := (r1 : Int)
    let R2 : Int := (r2 : Int)
    let lam1Num : Int := 3 * R1 * (N - 2) - 2 * (N - 2 * R1)
    let lam1Den : Int := R1 * (N - 2)
    let lam2Num : Int := 3 * R2 * (N - 2) - 2 * (N - 2 * R2)
    let lam2Den : Int := R2 * (N - 2)
    let gapDen : Int := 2 * N * (R2 - R1) * lamDen
    let tNum : Int := R2 * (lamNum * lam1Den - lam1Num * lamDen)
    let oneMinusTNum : Int := R1 * (lam2Num * lamDen - lamNum * lam2Den)
    0 < gapDen ∧ 0 ≤ tNum ∧ 0 ≤ oneMinusTNum ∧
    tNum + oneMinusTNum = gapDen ∧
    -- Exact chord value identity:
    -- (1 - theta) * Phi_r1 + theta * Phi_r2 = Phi_r1 + slope * (lambda - lambda_r1)
    (oneMinusTNum * (R1 * (N - 1) * (N - R2)) + tNum * (R2 * (N - 1) * (N - R1))) =
      gapDen * (R1 * (N - 1) * (N - R2)) + tNum * (N * (N - 1) * (R2 - R1)) := by
  intro N R1 R2 lam1Num lam1Den lam2Num lam2Den gapDen tNum oneMinusTNum
  have hn4 : 4 ≤ n := by
    have : 2 * 2 ≤ r2 * k2 := Nat.mul_le_mul (by omega) hk2
    omega
  have hgap_pos : 0 < gapDen := by
    change 0 < 2 * N * (R2 - R1) * lamDen
    exact int_mul_pos_pure (int_mul_pos_pure (by omega) (by omega)) hlamD
  have ht_nonneg : 0 ≤ tNum := by
    change 0 ≤ (r2 : Int) * (lamNum * ((r1 : Int) * ((n : Int) - 2)) - (3 * (r1 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r1 : Int))) * lamDen)
    exact int_mul_nonneg_pure (by omega) (by omega)
  have h1mt_nonneg : 0 ≤ oneMinusTNum := by
    change 0 ≤ (r1 : Int) * ((3 * (r2 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r2 : Int))) * lamDen - lamNum * ((r2 : Int) * ((n : Int) - 2)))
    exact int_mul_nonneg_pure (by omega) (by omega)
  have hpart : tNum + oneMinusTNum = gapDen := by
    have hT1 : tNum = R2 * (lamNum * (R1 * (N - 2))) - R2 * (3 * R1 * (N - 2) * lamDen) +
        R2 * (2 * N * lamDen) - R2 * (2 * (2 * R1) * lamDen) := by
      change R2 * (lamNum * (R1 * (N - 2)) - (3 * R1 * (N - 2) - 2 * (N - 2 * R1)) * lamDen) = _
      rw [Int.mul_sub 2 N (2 * R1), Int.sub_mul (3 * R1 * (N - 2)) (2 * N - 2 * (2 * R1)) lamDen,
          Int.sub_mul (2 * N) (2 * (2 * R1)) lamDen, Int.mul_sub R2, Int.mul_sub R2, Int.mul_sub R2]
      omega
    have hT2 : oneMinusTNum = R1 * (3 * R2 * (N - 2) * lamDen) - R1 * (2 * N * lamDen) +
        R1 * (2 * (2 * R2) * lamDen) - R1 * (lamNum * (R2 * (N - 2))) := by
      change R1 * ((3 * R2 * (N - 2) - 2 * (N - 2 * R2)) * lamDen - lamNum * (R2 * (N - 2))) = _
      rw [Int.mul_sub 2 N (2 * R2), Int.sub_mul (3 * R2 * (N - 2)) (2 * N - 2 * (2 * R2)) lamDen,
          Int.sub_mul (2 * N) (2 * (2 * R2)) lamDen, Int.mul_sub R1, Int.mul_sub R1, Int.mul_sub R1]
      omega
    have hA : R2 * (lamNum * (R1 * (N - 2))) = R1 * (lamNum * (R2 * (N - 2))) := by ac_rfl
    have hB : R2 * (3 * R1 * (N - 2) * lamDen) = R1 * (3 * R2 * (N - 2) * lamDen) := by ac_rfl
    have hC : R2 * (2 * (2 * R1) * lamDen) = R1 * (2 * (2 * R2) * lamDen) := by ac_rfl
    have hD : R2 * (2 * N * lamDen) - R1 * (2 * N * lamDen) = gapDen := by
      change R2 * (2 * N * lamDen) - R1 * (2 * N * lamDen) = 2 * N * (R2 - R1) * lamDen
      rw [Int.mul_sub (2 * N) R2 R1, Int.sub_mul (2 * N * R2) (2 * N * R1) lamDen]
      have e1 : R2 * (2 * N * lamDen) = 2 * N * R2 * lamDen := by ac_rfl
      have e2 : R1 * (2 * N * lamDen) = 2 * N * R1 * lamDen := by ac_rfl
      omega
    rw [hT1, hT2, hA, hB, hC]
    omega
  refine ⟨hgap_pos, ht_nonneg, h1mt_nonneg, hpart, ?_⟩
  rw [← hpart, Int.add_mul]
  have hdiff : R2 * (N - 1) * (N - R1) - R1 * (N - 1) * (N - R2) = N * (N - 1) * (R2 - R1) := by
    rw [Int.mul_sub (R2 * (N - 1)) N R1, Int.mul_sub (R1 * (N - 1)) N R2,
        Int.mul_sub (N * (N - 1)) R2 R1]
    have e1 : R2 * (N - 1) * R1 = R1 * (N - 1) * R2 := by ac_rfl
    have e2 : R2 * (N - 1) * N = N * (N - 1) * R2 := by ac_rfl
    have e3 : R1 * (N - 1) * N = N * (N - 1) * R1 := by ac_rfl
    omega
  have hmul : tNum * (R2 * (N - 1) * (N - R1)) - tNum * (R1 * (N - 1) * (N - R2)) =
      tNum * (N * (N - 1) * (R2 - R1)) := by
    rw [← Int.mul_sub, hdiff]
  omega
