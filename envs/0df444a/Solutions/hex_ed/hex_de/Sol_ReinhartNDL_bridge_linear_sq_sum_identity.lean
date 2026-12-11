-- Prove2me | solution 1 for ReinhartNDL.bridge_linear_sq_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:41:10.481208+00:00
-- url     : https://prove2.me/submissions/af6ef0ce-627b-4af8-91ea-db8506b95c40

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_37.hex_e1.Thm_ReinhartNDL_mul_sq
import Theorems.hex_0b.hex_87.Thm_ReinhartNDL_six_mul_sumSqNat
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub
import Theorems.hex_93.hex_2b.Thm_ReinhartNDL_two_mul_sumNat

open ReinhartNDL

theorem solution (p : Nat) :
    3 * linearProfileSqSum (p : Int) p = (p : Int) * ((p : Int) * (p : Int) + 2) := by
  have hgen : ∀ n : Nat,
      linearProfileSqSum (p : Int) n
        = (n : Int) * ((p : Int) * (p : Int))
          - 4 * (p : Int) * (sumNat n : Int)
          + 4 * (sumSqNat n : Int) := by
    intro n
    induction n with
    | zero => simp [linearProfileSqSum, sumNat, sumSqNat]
    | succ k ih =>
      simp only [linearProfileSqSum, sumNat, sumSqNat]
      rw [ih, sq_sub (p : Int) (2 * (k : Int))]
      have h2k : (2 * (k : Int)) * (2 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by
        rw [mul_sq 2 (k : Int)]; rfl
      have hpk : 2 * ((p : Int) * (2 * (k : Int))) = 4 * ((p : Int) * (k : Int)) := by
        rw [← Int.mul_assoc (p : Int) 2 (k : Int), Int.mul_comm (p : Int) 2,
            Int.mul_assoc 2 (p : Int) (k : Int), ← Int.mul_assoc 2 2 ((p : Int) * (k : Int))]
        rfl
      have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
      have hc2 : ((sumNat k + k : Nat) : Int) = (sumNat k : Int) + (k : Int) := Int.natCast_add _ _
      have hc3 : ((sumSqNat k + k * k : Nat) : Int)
          = (sumSqNat k : Int) + (k : Int) * (k : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [h2k, hpk, hc1, hc2, hc3]
      rw [Int.add_mul (k : Int) 1, Int.one_mul, Int.mul_add (4 * (p : Int)),
          Int.mul_add 4, Int.mul_assoc 4 (p : Int) (k : Int)]
      omega
  have hp := hgen p
  have h2 := two_mul_sumNat p
  have h6 := six_mul_sumSqNat p
  have h2z : 2 * (sumNat p : Int) = (p : Int) * ((p - 1 : Nat) : Int) := by
    exact_mod_cast h2
  have h6z : 6 * (sumSqNat p : Int) + 3 * ((p : Int) * (p : Int))
      = 2 * ((p : Int) * (p : Int) * (p : Int)) + (p : Int) := by
    exact_mod_cast h6
  cases p with
  | zero => rfl
  | succ r =>
    have hsub : ((r + 1 - 1 : Nat) : Int) = (r : Int) := rfl
    rw [hsub] at h2z
    let u : Int := ((r + 1 : Nat) : Int)
    have hr : (r : Int) = u - 1 := by
      have hu : u = (r : Int) + 1 := Int.natCast_succ r
      omega
    rw [hr] at h2z
    change 3 * linearProfileSqSum u (r + 1) = u * (u * u + 2)
    change linearProfileSqSum u (r + 1)
        = u * (u * u) - 4 * u * (sumNat (r + 1) : Int) + 4 * (sumSqNat (r + 1) : Int) at hp
    change 2 * (sumNat (r + 1) : Int) = u * (u - 1) at h2z
    change 6 * (sumSqNat (r + 1) : Int) + 3 * (u * u) = 2 * (u * u * u) + u at h6z
    rw [hp]
    have hmid : 3 * (4 * u * (sumNat (r + 1) : Int)) = 6 * u * (2 * (sumNat (r + 1) : Int)) := by
      rw [Int.mul_assoc 4 u, ← Int.mul_assoc 3 4, Int.mul_assoc 6 u,
          ← Int.mul_assoc u 2, Int.mul_comm u 2, Int.mul_assoc 2 u, ← Int.mul_assoc 6 2]
      rfl
    have hsq3 : 3 * (4 * (sumSqNat (r + 1) : Int)) = 2 * (6 * (sumSqNat (r + 1) : Int)) := by
      rw [← Int.mul_assoc 3 4, ← Int.mul_assoc 2 6]; rfl
    have hstep : 3 * (u * (u * u) - 4 * u * (sumNat (r + 1) : Int) + 4 * (sumSqNat (r + 1) : Int))
        = 3 * (u * (u * u)) - 6 * u * (u * (u - 1)) + 2 * (6 * (sumSqNat (r + 1) : Int)) := by
      rw [Int.mul_add 3, Int.mul_sub 3, hmid, h2z, hsq3]
    rw [hstep]
    have h1 : 6 * u * (u * (u - 1)) = 6 * (u * (u * u)) - 6 * (u * u) := by
      rw [Int.mul_sub u u 1, Int.mul_one, Int.mul_sub (6 * u),
          Int.mul_assoc 6 u (u * u), Int.mul_assoc 6 u u]
    have hcube : u * u * u = u * (u * u) := Int.mul_assoc u u u
    have h3 : u * (u * u + 2) = u * (u * u) + 2 * u := by
      rw [Int.mul_add u, Int.mul_comm u 2]
    rw [h1, h3]
    rw [hcube] at h6z
    omega
