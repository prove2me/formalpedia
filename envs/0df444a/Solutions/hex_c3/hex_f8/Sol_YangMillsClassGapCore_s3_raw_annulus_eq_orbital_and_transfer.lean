-- Prove2me | solution 1 for YangMillsClassGapCore.s3_raw_annulus_eq_orbital_and_transfer
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:03:23.123089+00:00
-- url     : https://prove2.me/submissions/270f8aae-57be-4cea-9b28-2d8298876266

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
set_option maxHeartbeats 4000000 in
theorem solution (a1 a2 : Nat) (g h : S3) :
    s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 4 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 5 * s3ClassTransfer (a1 + a2) g h := by
  have Q : ∀ (k1 k2 : S3 → Int), k1 .r2 = k1 .r → k1 .sr = k1 .s → k1 .sr2 = k1 .s →
      k2 .r2 = k2 .r → k2 .sr = k2 .s → k2 .sr2 = k2 .s → ∀ G H : S3,
      (sumS3 fun e1 => sumS3 fun e2 => sumS3 fun u =>
        k1 (s3Mul (s3Mul G (s3Mul e1 e2)) u) * k2 (s3Mul (s3Mul (s3Inv u) H) (s3Inv (s3Mul e1 e2))))
      = 6 * sumS3 (fun x => sumS3 fun v => k1 v * k2 (s3Mul (s3Inv v) (s3Mul (s3Mul (s3Mul G x) H) (s3Inv x)))) := by
    intro k1 k2 h1 h2 h3 h4 h5 h6 G H
    cases G <;> cases H <;> simp only [sumS3, s3Mul, s3Inv, h1, h2, h3, h4, h5, h6] <;> grind
  have R : ∀ (f : S3 → Int), f .r2 = f .r → f .sr = f .s → f .sr2 = f .s → ∀ g h : S3,
      (sumS3 fun a => sumS3 fun b => sumS3 fun x =>
        f (s3Mul (s3Mul (s3Mul (conj s3Group a g) x) (conj s3Group b (s3Inv h))) (s3Inv x)))
      = 36 * sumS3 (fun y => f (annularWord s3Group g h y)) := by
    intro f h1 h2 h3 g h
    cases g <;> cases h <;> simp only [sumS3, s3Mul, s3Inv, conj, annularWord, s3Group, h1, h2, h3] <;> omega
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
  have Q' := Q (s3Kernel a1) (s3Kernel a2) rfl rfl rfl rfl rfl rfl
  have R' := R (s3Kernel (a1 + a2)) rfl rfl rfl g h
  unfold s3RawAnnulusTwoFaceCut2
  simp only [Q', mig, lin]
  rw [R', bgp]
  constructor <;> grind
