-- Prove2me | solution 2 for YangMillsClassGapCore.s3_regular_quad_annulus_eq_orbital_and_transfer
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:17:01.997845+00:00
-- url     : https://prove2.me/submissions/b88d6bef-4df2-4dff-a0cf-4ac72ea53098

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_24.hex_af.Thm_YangMillsClassGapCore_group_inv_inv
import Theorems.hex_9d.hex_32.Thm_YangMillsClassGapCore_group_inv_mul
import Theorems.hex_09.hex_c9.Thm_YangMillsClassGapCore_s3Kernel_central
import Theorems.hex_06.hex_a5.Thm_YangMillsClassGapCore_s3Mul_assoc
import Theorems.hex_54.hex_f9.Thm_YangMillsClassGapCore_s3_boundary_gauge_projection_universal
import Theorems.hex_d6.hex_16.Thm_YangMillsClassGapCore_s3_migdal_convolution_universal
import Theorems.hex_e9.hex_b0.Thm_YangMillsClassGapCore_sumS3_const
import Theorems.hex_84.hex_6f.Thm_YangMillsClassGapCore_sumS3_const_mul

open YangMillsClassGapCore

theorem solution (a1 a2 : Nat) (g h : S3) :
    s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 3 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 4 * s3ClassTransfer (a1 + a2) g h := by
  have hcyc1 : ∀ b1 c1 q1 q2 : S3,
      s3Kernel a1 (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
      = s3Kernel a1 (s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1) q2) := by
    intro b1 c1 q1 q2
    have hc := s3Kernel_central a1 (s3Mul b1 q2) (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
    have heq : conj s3Group (s3Mul b1 q2) (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
        = s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1) q2 := by
      unfold conj
      change s3Mul (s3Mul (s3Inv (s3Mul b1 q2)) (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))) (s3Mul b1 q2)
          = s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1) q2
      have him : s3Inv (s3Mul b1 q2) = s3Mul (s3Inv q2) (s3Inv b1) := group_inv_mul s3Group b1 q2
      have hli : ∀ x : S3, s3Mul (s3Inv x) x = .e := s3Group.mul_left_inv
      have hom : ∀ x : S3, s3Mul .e x = x := s3Group.one_mul
      rw [him]
      simp only [s3Mul_assoc]
      rw [← s3Mul_assoc (s3Inv b1) b1, hli, hom]
      rw [← s3Mul_assoc (s3Inv q2) q2, hli, hom]
    rw [← hc, heq]
  have hcyc2 : ∀ b1 c1 q1 q2 : S3,
      s3Kernel a2 (s3Mul (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)) (s3Inv q2))
      = s3Kernel a2 (s3Mul (s3Inv q2) (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1))) := by
    intro b1 c1 q1 q2
    let X := s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)
    have hc := s3Kernel_central a2 (s3Inv q2) (s3Mul (s3Inv q2) X)
    have heq : conj s3Group (s3Inv q2) (s3Mul (s3Inv q2) X) = s3Mul X (s3Inv q2) := by
      unfold conj
      change s3Mul (s3Mul (s3Inv (s3Inv q2)) (s3Mul (s3Inv q2) X)) (s3Inv q2) = s3Mul X (s3Inv q2)
      have hii : s3Inv (s3Inv q2) = q2 := group_inv_inv s3Group q2
      have hri : s3Mul q2 (s3Inv q2) = .e := s3Group.mul_right_inv q2
      have hom : s3Mul .e X = X := s3Group.one_mul X
      rw [hii, ← s3Mul_assoc q2 (s3Inv q2) X, hri, hom]
    rw [← heq, hc]
  have hstep : s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 3 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y)) := by
    unfold s3RegularQuadAnnulus
    have hinner : ∀ b1 c1 q1 : S3,
        sumS3 (fun q2 =>
          s3Kernel a1 (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
          * s3Kernel a2 (s3Mul (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)) (s3Inv q2)))
        = 6 * s3Kernel (a1 + a2) (annularWord s3Group g h q1) := by
      intro b1 c1 q1
      have hfun : (fun q2 =>
          s3Kernel a1 (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
          * s3Kernel a2 (s3Mul (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)) (s3Inv q2)))
        = (fun q2 =>
          s3Kernel a1 (s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1) q2)
          * s3Kernel a2 (s3Mul (s3Inv q2) (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)))) := by
        funext q2
        rw [hcyc1, hcyc2]
      rw [hfun]
      rw [s3_migdal_convolution_universal a1 a2
        (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1)
        (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1))]
      have hconj : s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1)
            (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1))
          = conj s3Group (s3Mul q1 c1) (annularWord s3Group g h q1) := by
        unfold conj annularWord
        change s3Mul (s3Mul (s3Mul (s3Inv c1) (s3Inv q1)) b1)
            (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1))
          = s3Mul (s3Mul (s3Inv (s3Mul q1 c1)) (s3Mul (s3Mul (s3Mul g q1) (s3Inv h)) (s3Inv q1))) (s3Mul q1 c1)
        have him : s3Inv (s3Mul q1 c1) = s3Mul (s3Inv c1) (s3Inv q1) := group_inv_mul s3Group q1 c1
        have hri : ∀ x : S3, s3Mul x (s3Inv x) = .e := s3Group.mul_right_inv
        have hli : ∀ x : S3, s3Mul (s3Inv x) x = .e := s3Group.mul_left_inv
        have hom : ∀ x : S3, s3Mul .e x = x := s3Group.one_mul
        rw [him]
        simp only [s3Mul_assoc]
        rw [← s3Mul_assoc b1 (s3Inv b1), hri, hom]
        rw [← s3Mul_assoc (s3Inv q1) q1, hli, hom]
      rw [hconj, s3Kernel_central]
    simp only [hinner, sumS3_const_mul, sumS3_const]
    have hpow3 : (6 : Int) ^ 3 = 6 * (6 * 6) := by decide
    rw [hpow3]
    simp only [Int.mul_assoc]
  constructor
  · exact hstep
  · rw [hstep, s3_boundary_gauge_projection_universal]
    have hpow4 : (6 : Int) ^ 4 = (6 : Int) ^ 3 * 6 := by decide
    rw [hpow4, Int.mul_assoc]
