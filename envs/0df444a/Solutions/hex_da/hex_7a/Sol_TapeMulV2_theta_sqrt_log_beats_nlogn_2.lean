-- Prove2me | solution 2 for TapeMulV2.theta_sqrt_log_beats_nlogn
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:00:47.911422+00:00
-- url     : https://prove2.me/submissions/42855e38-bf25-4a52-b301-385c363d9583

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_ed.hex_1b.Thm_TapeMulV2_ceilTwoSqrt_spec
import Theorems.hex_4d.hex_30.Thm_TapeMulV2_log2_ge_of_pow2_le

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (C n : Nat) (hC : 1 ≤ C)
    (hn : 2 ^ ((2 * C + 2) * (2 * C + 2)) ≤ n) :
    C * (n * ceilTwoSqrt (Nat.log2 n)) < n * Nat.log2 n := by
  have hlog : (2 * C + 2) * (2 * C + 2) ≤ Nat.log2 n :=
    log2_ge_of_pow2_le ((2 * C + 2) * (2 * C + 2)) n hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  generalize hm_eq : Nat.log2 n = m at hlog ⊢
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ 2 * C + 2 := by omega
    have : 1 * 1 ≤ (2 * C + 2) * (2 * C + 2) := Nat.mul_le_mul this this
    omega
  have hspec := ceilTwoSqrt_spec m hm_pos
  generalize hs_eq : ceilTwoSqrt m = s at hspec ⊢
  have hCs_lt : C * s < m := by
    have h4C2 : 4 * C * C + 8 * C + 4 = (2 * C + 2) * (2 * C + 2) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have ha : 2 * C * (2 * C) = 4 * C * C := by
        calc 2 * C * (2 * C)
            = 2 * (C * (2 * C)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (C * C)) := by rw [← Nat.mul_assoc C, Nat.mul_comm C 2, Nat.mul_assoc]
          _ = (2 * 2) * (C * C) := (Nat.mul_assoc _ _ _).symm
          _ = 4 * (C * C) := rfl
          _ = 4 * C * C := (Nat.mul_assoc 4 C C).symm
      omega
    have hm_ge : 4 * C * C + 8 * C + 4 ≤ m := by omega
    have hCm : C < m := by omega
    have hC_sq : (C * (s - 1)) * (C * (s - 1)) < (m - C) * (m - C) := by
      have h1 : (C * (s - 1)) * (C * (s - 1)) = (C * C) * ((s - 1) * (s - 1)) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (s - 1), Nat.mul_comm (s - 1) C, Nat.mul_assoc, ← Nat.mul_assoc]
      have h2 : (C * C) * ((s - 1) * (s - 1)) < (C * C) * (4 * m) :=
        Nat.mul_lt_mul_of_pos_left hspec.1 (Nat.mul_pos hC hC)
      have h3 : (C * C) * (4 * m) = (4 * C * C) * m := by
        calc (C * C) * (4 * m)
            = 4 * m * (C * C) := Nat.mul_comm _ _
          _ = 4 * (m * (C * C)) := Nat.mul_assoc _ _ _
          _ = 4 * ((C * C) * m) := by rw [Nat.mul_comm m (C * C)]
          _ = (4 * (C * C)) * m := (Nat.mul_assoc _ _ _).symm
          _ = (4 * C * C) * m := by rw [← Nat.mul_assoc 4 C C]
      have h4 : (4 * C * C + 2 * C) * m ≤ m * m :=
        Nat.mul_le_mul_right m (by omega)
      have h5 : (m - C) * (m - C) + 2 * C * m = m * m + C * C := by
        have e1 : (m - C) * (m - C) + (m - C) * C = (m - C) * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hCm)]
        have e2 : (m - C) * m + C * m = m * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hCm)]
        have e3 : (m - C) * C + C * C = m * C := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hCm)]
        have e4 : m * C = C * m := Nat.mul_comm m C
        have e5 : 2 * C * m = C * m + C * m := by rw [Nat.mul_assoc, Nat.two_mul]
        omega
      have h6 : (4 * C * C + 2 * C) * m = (4 * C * C) * m + 2 * C * m := Nat.add_mul _ _ _
      omega
    have hlt_sub : C * (s - 1) < m - C := by
      match Nat.lt_or_ge (C * (s - 1)) (m - C) with
      | Or.inl h => exact h
      | Or.inr hle =>
          have := Nat.mul_le_mul hle hle
          omega
    have hs_pos : 1 ≤ s := by
      match s with
      | 0 => simp at hspec; omega
      | _ + 1 => omega
    have hdist : C * s = C * (s - 1) + C := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs_pos]
    omega
  have hre : C * (n * s) = n * (C * s) := by
    rw [← Nat.mul_assoc, Nat.mul_comm C n, Nat.mul_assoc]
  rw [hre]
  exact Nat.mul_lt_mul_of_pos_left hCs_lt hn_pos
