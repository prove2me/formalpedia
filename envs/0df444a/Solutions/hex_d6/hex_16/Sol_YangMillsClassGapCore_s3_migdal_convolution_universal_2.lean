-- Prove2me | solution 2 for YangMillsClassGapCore.s3_migdal_convolution_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:14:46.403113+00:00
-- url     : https://prove2.me/submissions/d6870fb0-87e7-4700-abcd-b54c09966fa8

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_5c.hex_39.Thm_YangMillsClassGapCore_s3_schur_character_convolution

open YangMillsClassGapCore

theorem solution (a b : Nat) (A B : S3) :
    sumS3 (fun u => s3Kernel a (s3Mul A u) * s3Kernel b (s3Mul (s3Inv u) B))
      = 6 * s3Kernel (a + b) (s3Mul A B) := by
  have h00 := s3_schur_character_convolution .triv .triv A B
  have h01 := s3_schur_character_convolution .triv .sgn A B
  have h02 := s3_schur_character_convolution .triv .std A B
  have h10 := s3_schur_character_convolution .sgn .triv A B
  have h11 := s3_schur_character_convolution .sgn .sgn A B
  have h12 := s3_schur_character_convolution .sgn .std A B
  have h20 := s3_schur_character_convolution .std .triv A B
  have h21 := s3_schur_character_convolution .std .sgn A B
  have h22 := s3_schur_character_convolution .std .std A B
  simp only [s3Dim, Int.one_mul, ↓reduceIte] at h00 h11
  simp only [s3Dim, Int.one_mul, reduceCtorEq, ↓reduceIte] at h01 h02 h10 h12 h20 h21
  simp only [s3Dim, ↓reduceIte] at h22
  have h20' : sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .triv (s3Mul (s3Inv u) B)) = 0 := by omega
  have h21' : sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .sgn (s3Mul (s3Inv u) B)) = 0 := by omega
  have h22' : sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .std (s3Mul (s3Inv u) B)) = 3 * s3Chi .std (s3Mul A B) := by omega
  let c0a : Int := (6 : Int) ^ a
  let c1a : Int := (3 : Int) ^ a
  let c2a : Int := 2 * (2 : Int) ^ a
  let c0b : Int := (6 : Int) ^ b
  let c1b : Int := (3 : Int) ^ b
  let c2b : Int := 2 * (2 : Int) ^ b
  have hexpand :
      sumS3 (fun u => s3Kernel a (s3Mul A u) * s3Kernel b (s3Mul (s3Inv u) B))
      = c0a * c0b * sumS3 (fun u => s3Chi .triv (s3Mul A u) * s3Chi .triv (s3Mul (s3Inv u) B))
      + c0a * c1b * sumS3 (fun u => s3Chi .triv (s3Mul A u) * s3Chi .sgn (s3Mul (s3Inv u) B))
      + c0a * c2b * sumS3 (fun u => s3Chi .triv (s3Mul A u) * s3Chi .std (s3Mul (s3Inv u) B))
      + c1a * c0b * sumS3 (fun u => s3Chi .sgn (s3Mul A u) * s3Chi .triv (s3Mul (s3Inv u) B))
      + c1a * c1b * sumS3 (fun u => s3Chi .sgn (s3Mul A u) * s3Chi .sgn (s3Mul (s3Inv u) B))
      + c1a * c2b * sumS3 (fun u => s3Chi .sgn (s3Mul A u) * s3Chi .std (s3Mul (s3Inv u) B))
      + c2a * c0b * sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .triv (s3Mul (s3Inv u) B))
      + c2a * c1b * sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .sgn (s3Mul (s3Inv u) B))
      + c2a * c2b * sumS3 (fun u => s3Chi .std (s3Mul A u) * s3Chi .std (s3Mul (s3Inv u) B)) := by
    unfold s3Kernel sumS3
    dsimp only [c0a, c1a, c2a, c0b, c1b, c2b]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
    omega
  rw [hexpand, h00, h01, h02, h10, h11, h12, h20', h21', h22']
  unfold s3Kernel
  dsimp only [c0a, c1a, c2a, c0b, c1b, c2b]
  have hp6 : (6 : Int) ^ (a + b) = (6 : Int) ^ a * (6 : Int) ^ b := Int.pow_add 6 a b
  have hp3 : (3 : Int) ^ (a + b) = (3 : Int) ^ a * (3 : Int) ^ b := Int.pow_add 3 a b
  have hp2 : (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b := Int.pow_add 2 a b
  rw [hp6, hp3, hp2]
  have h12 : (2 : Int) * (2 : Int) ^ a * (2 * (2 : Int) ^ b) * (3 * s3Chi .std (s3Mul A B))
      = 6 * (2 * ((2 : Int) ^ a * (2 : Int) ^ b) * s3Chi .std (s3Mul A B)) := by
    have hmul : (2 : Int) * (2 : Int) ^ a * (2 * (2 : Int) ^ b) * (3 * s3Chi .std (s3Mul A B))
        = (2 * 2 * 3) * ((2 : Int) ^ a * (2 : Int) ^ b * s3Chi .std (s3Mul A B)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have hmul2 : 6 * (2 * ((2 : Int) ^ a * (2 : Int) ^ b) * s3Chi .std (s3Mul A B))
        = (6 * 2) * ((2 : Int) ^ a * (2 : Int) ^ b * s3Chi .std (s3Mul A B)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [hmul, hmul2]
    rfl
  rw [h12]
  simp only [Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
