-- Prove2me | solution 1 for ReinhartNDL.bridge_cubic_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:40:53.780971+00:00
-- url     : https://prove2.me/submissions/c8b8c449-6fa7-4e22-8574-f07d255b441c

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_0b.hex_87.Thm_ReinhartNDL_six_mul_sumSqNat
import Theorems.hex_93.hex_2b.Thm_ReinhartNDL_two_mul_sumNat

open ReinhartNDL

theorem solution (m : Nat) :
    6 * bridgeWeightSum m m + m = m * m * m := by
  have hgen : ∀ n : Nat, n ≤ m → bridgeWeightSum m n + sumSqNat n = m * sumNat n := by
    intro n hn
    induction n with
    | zero => simp [bridgeWeightSum, sumSqNat, sumNat]
    | succ k ih =>
      have hk : k ≤ m := Nat.le_of_succ_le hn
      have ihk := ih hk
      simp only [bridgeWeightSum, sumSqNat, sumNat]
      rw [Nat.mul_add m (sumNat k) k]
      have hkm : k * (m - k) + k * k = m * k := by
        rw [← Nat.mul_add k (m - k) k, Nat.sub_add_cancel hk, Nat.mul_comm k m]
      omega
  have hm := hgen m (Nat.le_refl m)
  have h2 := two_mul_sumNat m
  have h6 := six_mul_sumSqNat m
  have h6m : 6 * (m * sumNat m) = 3 * (m * (2 * sumNat m)) := by
    rw [← Nat.mul_assoc m 2 (sumNat m), Nat.mul_comm m 2, Nat.mul_assoc 2 m (sumNat m),
        ← Nat.mul_assoc 3 2 (m * sumNat m)]
  have hmul : 6 * bridgeWeightSum m m + 6 * sumSqNat m = 3 * (m * (m * (m - 1))) := by
    have hstep : 6 * (bridgeWeightSum m m + sumSqNat m) = 6 * (m * sumNat m) :=
      congrArg (6 * ·) hm
    rw [Nat.mul_add 6, h6m, h2] at hstep
    exact hstep
  cases m with
  | zero => rfl
  | succ r =>
    have hsub : (r + 1) - 1 = r := rfl
    rw [hsub] at hmul
    have hexp : (r + 1) * ((r + 1) * r) + (r + 1) * (r + 1) = (r + 1) * (r + 1) * (r + 1) := by
      have ha : (r + 1) * r + (r + 1) = (r + 1) * (r + 1) := by
        rw [Nat.mul_add (r + 1) r 1, Nat.mul_one]
      calc (r + 1) * ((r + 1) * r) + (r + 1) * (r + 1)
          = (r + 1) * ((r + 1) * r + (r + 1)) := (Nat.mul_add (r + 1) _ _).symm
        _ = (r + 1) * ((r + 1) * (r + 1)) := by rw [ha]
        _ = (r + 1) * (r + 1) * (r + 1) := (Nat.mul_assoc (r + 1) (r + 1) (r + 1)).symm
    omega
