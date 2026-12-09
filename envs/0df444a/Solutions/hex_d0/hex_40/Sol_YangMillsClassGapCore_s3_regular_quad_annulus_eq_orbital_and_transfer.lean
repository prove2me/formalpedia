-- Prove2me | solution 1 for YangMillsClassGapCore.s3_regular_quad_annulus_eq_orbital_and_transfer
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:02:02.661893+00:00
-- url     : https://prove2.me/submissions/87e1a9d3-cdf2-4232-918b-ed1780fc8dd5

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
set_option maxHeartbeats 4000000 in
theorem solution (a1 a2 : Nat) (g h : S3) :
    s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 3 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 4 * s3ClassTransfer (a1 + a2) g h := by
  have key : ∀ (k1 k2 : S3 → Int), k1 .r2 = k1 .r → k1 .sr = k1 .s → k1 .sr2 = k1 .s →
      k2 .r2 = k2 .r → k2 .sr = k2 .s → k2 .sr2 = k2 .s → ∀ g h : S3,
      (sumS3 fun b1 => sumS3 fun c1 => sumS3 fun q1 => sumS3 fun q2 =>
        k1 (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
        * k2 (s3Mul (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)) (s3Inv q2)))
      = 36 * sumS3 (fun q => sumS3 fun u => k1 u * k2 (s3Mul (s3Inv u) (annularWord s3Group g h q))) := by
    intro k1 k2 h1 h2 h3 h4 h5 h6 g h
    cases g <;> cases h <;> simp only [sumS3, s3Mul, s3Inv, annularWord, s3Group, h1, h2, h3, h4, h5, h6] <;> grind
  have mig : ∀ (a b : Nat) (B : S3), sumS3 (fun u => s3Kernel a u * s3Kernel b (s3Mul (s3Inv u) B))
      = 6 * s3Kernel (a + b) B := by
    intro a b B
    cases B <;> simp only [sumS3, s3Mul, s3Inv, s3Kernel, s3Chi, Int.pow_add] <;> grind
  have bgp : ∀ (t : Nat) (g h : S3), sumS3 (fun x => s3Kernel t (annularWord s3Group g h x))
      = 6 * s3ClassTransfer t g h := by
    intro t g h
    cases g <;> cases h <;> simp only [sumS3, annularWord, s3Group, s3Mul, s3Inv, s3Kernel, s3ClassTransfer, s3Chi] <;> grind
  have lin : ∀ (c : Int) (f : S3 → Int), sumS3 (fun x => c * f x) = c * sumS3 f := by
    intro c f; simp only [sumS3]; grind
  have e1 : s3RegularQuadAnnulus a1 a2 g h = 36 * sumS3 (fun q => sumS3 fun u =>
      s3Kernel a1 u * s3Kernel a2 (s3Mul (s3Inv u) (annularWord s3Group g h q))) :=
    key (s3Kernel a1) (s3Kernel a2) rfl rfl rfl rfl rfl rfl g h
  rw [e1]
  simp only [mig, lin]
  rw [bgp]
  constructor <;> grind
