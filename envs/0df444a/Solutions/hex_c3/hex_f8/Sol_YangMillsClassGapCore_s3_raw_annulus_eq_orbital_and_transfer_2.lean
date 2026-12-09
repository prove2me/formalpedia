-- Prove2me | solution 2 for YangMillsClassGapCore.s3_raw_annulus_eq_orbital_and_transfer
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:16:08.096801+00:00
-- url     : https://prove2.me/submissions/4f328573-e578-462d-873b-3d9c068a086b

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_8a.hex_d7.Thm_YangMillsClassGapCore_conj_inv
import Theorems.hex_34.hex_72.Thm_YangMillsClassGapCore_lemma37_central_prefix_reduction
import Theorems.hex_09.hex_c9.Thm_YangMillsClassGapCore_s3Kernel_central
import Theorems.hex_06.hex_a5.Thm_YangMillsClassGapCore_s3Mul_assoc
import Theorems.hex_54.hex_f9.Thm_YangMillsClassGapCore_s3_boundary_gauge_projection_universal
import Theorems.hex_d6.hex_16.Thm_YangMillsClassGapCore_s3_migdal_convolution_universal
import Theorems.hex_e9.hex_b0.Thm_YangMillsClassGapCore_sumS3_const
import Theorems.hex_84.hex_6f.Thm_YangMillsClassGapCore_sumS3_const_mul
import Theorems.hex_2c.hex_97.Thm_YangMillsClassGapCore_sumS3_shift_left
import Theorems.hex_35.hex_c0.Thm_YangMillsClassGapCore_sumS3_shift_right

open YangMillsClassGapCore

theorem solution (a1 a2 : Nat) (g h : S3) :
    s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 4 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 5 * s3ClassTransfer (a1 + a2) g h := by
  have hstep : s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 4 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y)) := by
    unfold s3RawAnnulusTwoFaceCut2
    -- Step 1: Collapse internal disk chord `u_int` pointwise via Migdal convolution (Lemma 3.6)
    have h1 : ∀ a1p b1p e1 e2 : S3,
        sumS3 (fun u_int =>
          s3Kernel a1 (s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2)) u_int)
          * s3Kernel a2 (s3Mul (s3Mul (s3Inv u_int) (conj s3Group b1p (s3Inv h))) (s3Inv (s3Mul e1 e2))))
        = 6 * s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) (s3Mul e1 e2)) := by
      intro a1p b1p e1 e2
      have hreassoc : (fun u_int =>
          s3Kernel a1 (s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2)) u_int)
          * s3Kernel a2 (s3Mul (s3Mul (s3Inv u_int) (conj s3Group b1p (s3Inv h))) (s3Inv (s3Mul e1 e2))))
        = (fun u_int =>
          s3Kernel a1 (s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2)) u_int)
          * s3Kernel a2 (s3Mul (s3Inv u_int) (s3Mul (conj s3Group b1p (s3Inv h)) (s3Inv (s3Mul e1 e2))))) := by
        funext u_int
        rw [s3Mul_assoc (s3Inv u_int)]
      rw [hreassoc]
      rw [s3_migdal_convolution_universal a1 a2
        (s3Mul (conj s3Group a1p g) (s3Mul e1 e2))
        (s3Mul (conj s3Group b1p (s3Inv h)) (s3Inv (s3Mul e1 e2)))]
      have hword : s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2))
          (s3Mul (conj s3Group b1p (s3Inv h)) (s3Inv (s3Mul e1 e2)))
          = annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) (s3Mul e1 e2) := by
        unfold annularWord
        have hcinv : s3Inv (conj s3Group b1p h) = conj s3Group b1p (s3Inv h) :=
          conj_inv s3Group b1p h
        change s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2))
            (s3Mul (conj s3Group b1p (s3Inv h)) (s3Inv (s3Mul e1 e2)))
          = s3Mul (s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2))
              (s3Inv (conj s3Group b1p h))) (s3Inv (s3Mul e1 e2))
        rw [hcinv]
        simp only [s3Mul_assoc]
      rw [hword]
    simp only [h1]
    -- Step 2: Shift cut-path edge `e2 ↦ e1⁻¹ x` (left Haar invariance) and integrate `e1`
    have h2 : ∀ a1p b1p e1 : S3,
        sumS3 (fun e2 => 6 * s3Kernel (a1 + a2)
          (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) (s3Mul e1 e2)))
        = 6 * sumS3 (fun x => s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) x)) := by
      intro a1p b1p e1
      rw [sumS3_const_mul]
      rw [sumS3_shift_left e1 (fun x => s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) x))]
    simp only [h2]
    -- Step 3: Shift `x = a1p⁻¹ y b1p` (bi-invariance) and eliminate prefixes via Lemma 3.7 + centrality
    have h3 : ∀ a1p b1p : S3,
        sumS3 (fun x => s3Kernel (a1 + a2)
          (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) x))
        = sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y)) := by
      intro a1p b1p
      rw [← sumS3_shift_right b1p (fun z => s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) z))]
      rw [← sumS3_shift_left (s3Inv a1p) (fun z => s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h) (s3Mul z b1p)))]
      have hred : (fun y => s3Kernel (a1 + a2)
            (annularWord s3Group (conj s3Group a1p g) (conj s3Group b1p h)
              (s3Mul (s3Mul (s3Inv a1p) y) b1p)))
          = (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y)) := by
        funext y
        exact lemma37_central_prefix_reduction s3Group
          (s3Kernel (a1 + a2)) (s3Kernel_central (a1 + a2)) g h a1p b1p y
      rw [hred]
    simp only [h3]
    -- Step 4: Integrate constant outer sums over `e1`, `b1p`, `a1p` (`6 * 6 * 6 * 6 = 6^4`)
    simp only [sumS3_const]
    have hpow : (6 : Int) ^ 4 = 6 * (6 * (6 * 6)) := by decide
    rw [hpow]
    simp only [Int.mul_assoc]
  constructor
  · exact hstep
  · rw [hstep, s3_boundary_gauge_projection_universal]
    have hpow5 : (6 : Int) ^ 5 = (6 : Int) ^ 4 * 6 := by decide
    rw [hpow5, Int.mul_assoc]
