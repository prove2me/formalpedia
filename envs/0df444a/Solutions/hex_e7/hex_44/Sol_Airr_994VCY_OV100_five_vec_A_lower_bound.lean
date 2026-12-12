-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_A_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:29:56.20846+00:00
-- url     : https://prove2.me/submissions/cd186749-eca4-466a-a666-abfc1427fdd6

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D a : Int) (hD : 0 < D) (ha0 : 0 ≤ a)
    (hquad : 5 * a * a - 13 * a * D + 5 * D * D ≤ 0) :
    15 * D < 32 * a := by
  have hdiff : 1024 * (5 * a * a - 13 * a * D + 5 * D * D) =
      (15 * D - 32 * a) * (341 * D - 160 * a) + 5 * (D * D) := by
    have c1 : a * D = D * a := Int.mul_comm a D
    have k1 : ∀ x : Int, D * (341 * x) = 341 * (D * x) := fun x => Int.mul_left_comm D 341 x
    have k2 : ∀ x : Int, D * (160 * x) = 160 * (D * x) := fun x => Int.mul_left_comm D 160 x
    have k3 : ∀ x : Int, a * (341 * x) = 341 * (a * x) := fun x => Int.mul_left_comm a 341 x
    have k4 : ∀ x : Int, a * (160 * x) = 160 * (a * x) := fun x => Int.mul_left_comm a 160 x
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, k1, k2, k3, k4, c1]
    omega
  rcases Int.le_total (32 * a) (15 * D) with hle | hge
  · have hf1 : 0 ≤ 15 * D - 32 * a := by omega
    have hf2 : 0 ≤ 341 * D - 160 * a := by omega
    have hprod : 0 ≤ (15 * D - 32 * a) * (341 * D - 160 * a) := Int.mul_nonneg hf1 hf2
    have hDD : 0 < D * D := Int.mul_pos hD hD
    omega
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · have hDD : 0 < D * D := Int.mul_pos hD hD
      have h0 : 15 * D - 32 * a = 0 := by omega
      rw [h0, Int.zero_mul, Int.zero_add] at hdiff
      omega
