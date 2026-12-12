-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_Plb_delta_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:30:07.910483+00:00
-- url     : https://prove2.me/submissions/2c20f9c0-eb33-4c5f-b5b0-b4cbaeeda493

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D a d : Int)
    (hd0 : 0 ≤ d) (hda : d ≤ a) (ha_lo : 15 * D < 32 * a) (hD0 : 0 < D) :
    let w := 2 * a - d
    let Plb90 := 42 * a * a + 28 * a * w + 21 * a * D - 62 * w * w + 67 * w * D - 18 * D * D
    let Pdiag90 := -150 * a * a + 155 * a * D - 18 * D * D
    Plb90 = Pdiag90 + d * (220 * a - 67 * D - 62 * d) ∧
    Pdiag90 ≤ Plb90 ∧
    Pdiag90 - 21 * D * D = (3 * D - 5 * a) * (30 * a - 13 * D) := by
  dsimp only
  have hid1 : 42 * a * a + 28 * a * (2 * a - d) + 21 * a * D - 62 * (2 * a - d) * (2 * a - d) +
      67 * (2 * a - d) * D - 18 * D * D =
      (-150 * a * a + 155 * a * D - 18 * D * D) + d * (220 * a - 67 * D - 62 * d) := by
    have s1 : d * a = a * d := Int.mul_comm _ _
    have k1 : ∀ x, a * (2 * x) = 2 * (a * x) := fun x => Int.mul_left_comm _ _ x
    have k2 : ∀ x, d * (2 * x) = 2 * (d * x) := fun x => Int.mul_left_comm _ _ x
    have k3 : ∀ x, d * (220 * x) = 220 * (d * x) := fun x => Int.mul_left_comm _ _ x
    have k4 : ∀ x, d * (67 * x) = 67 * (d * x) := fun x => Int.mul_left_comm _ _ x
    have k5 : ∀ x, d * (62 * x) = 62 * (d * x) := fun x => Int.mul_left_comm _ _ x
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, k1, k2, k3, k4, k5, s1]
    omega
  have hid2 : (-150 * a * a + 155 * a * D - 18 * D * D) - 21 * D * D =
      (3 * D - 5 * a) * (30 * a - 13 * D) := by
    have s1 : D * a = a * D := Int.mul_comm _ _
    have k1 : ∀ x : Int, D * (30 * x) = 30 * (D * x) := fun x => Int.mul_left_comm D 30 x
    have k2 : ∀ x : Int, D * (13 * x) = 13 * (D * x) := fun x => Int.mul_left_comm D 13 x
    have k3 : ∀ x : Int, a * (30 * x) = 30 * (a * x) := fun x => Int.mul_left_comm a 30 x
    have k4 : ∀ x : Int, a * (13 * x) = 13 * (a * x) := fun x => Int.mul_left_comm a 13 x
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, k1, k2, k3, k4, s1]
    omega
  have hlin : 0 < 220 * a - 67 * D - 62 * d := by omega
  have hrem : 0 ≤ d * (220 * a - 67 * D - 62 * d) := Int.mul_nonneg hd0 (by omega)
  exact ⟨hid1, by omega, hid2⟩
