-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_Pdiag_concave_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:30:24.605393+00:00
-- url     : https://prove2.me/submissions/672f330a-a935-48ce-834e-f15c2da8f123

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D a x b : Int) (hax : a ≤ x) (hxb : x ≤ b) :
    let f (z : Int) := -150 * z * z + 155 * z * D - 18 * D * D
    (b - a) * f x = (b - x) * f a + (x - a) * f b + 150 * ((b - a) * ((x - a) * (b - x))) ∧
    ((f a ≤ f b → f a ≤ f x) ∧ (f b ≤ f a → f b ≤ f x)) := by
  dsimp only
  have hid : (b - a) * (-150 * x * x + 155 * x * D - 18 * D * D) =
      (b - x) * (-150 * a * a + 155 * a * D - 18 * D * D) +
      (x - a) * (-150 * b * b + 155 * b * D - 18 * D * D) +
      150 * ((b - a) * ((x - a) * (b - x))) := by
    have sw1 : ∀ t, x * (a * t) = a * (x * t) := fun t => Int.mul_left_comm _ _ t
    have sw2 : ∀ t, b * (a * t) = a * (b * t) := fun t => Int.mul_left_comm _ _ t
    have sw3 : ∀ t, b * (x * t) = x * (b * t) := fun t => Int.mul_left_comm _ _ t
    have p1 : x * a = a * x := Int.mul_comm _ _
    have p2 : b * a = a * b := Int.mul_comm _ _
    have p3 : b * x = x * b := Int.mul_comm _ _
    have k1 : ∀ y t : Int, y * (-150 * t) = -150 * (y * t) := fun y t => Int.mul_left_comm y (-150) t
    have k2 : ∀ y t : Int, y * (155 * t) = 155 * (y * t) := fun y t => Int.mul_left_comm y 155 t
    have k3 : ∀ y t : Int, y * (18 * t) = 18 * (y * t) := fun y t => Int.mul_left_comm y 18 t
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      k1, k2, k3, sw1, sw2, sw3, p1, p2, p3]
    omega
  refine ⟨hid, ?_, ?_⟩
  · intro hab
    rcases Int.lt_or_eq_of_le (show a ≤ b by omega) with hlt | heq
    · have hpos : 0 < b - a := by omega
      have h1 : 0 ≤ (x - a) * (b - x) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ (b - a) * ((x - a) * (b - x)) := Int.mul_nonneg (by omega) h1
      have h3 : (b - x) * (-150 * a * a + 155 * a * D - 18 * D * D) +
                (x - a) * (-150 * a * a + 155 * a * D - 18 * D * D) ≤
                (b - a) * (-150 * x * x + 155 * x * D - 18 * D * D) := by
        have hxb' := Int.mul_le_mul_of_nonneg_left hab (show 0 ≤ x - a by omega)
        omega
      have h4 : (b - x) * (-150 * a * a + 155 * a * D - 18 * D * D) +
                (x - a) * (-150 * a * a + 155 * a * D - 18 * D * D) =
                (b - a) * (-150 * a * a + 155 * a * D - 18 * D * D) := by
        rw [← Int.add_mul]; have : (b - x) + (x - a) = b - a := by omega
        rw [this]
      rw [h4] at h3
      rcases Int.le_total (-150 * a * a + 155 * a * D - 18 * D * D)
          (-150 * x * x + 155 * x * D - 18 * D * D) with hle | hge
      · exact hle
      · rcases Int.lt_or_eq_of_le hge with hlt2 | heq2
        · have := Int.mul_lt_mul_of_pos_left hlt2 hpos; omega
        · omega
    · have hxa : x = a := by omega
      rw [hxa]; exact Int.le_refl _
  · intro hba
    rcases Int.lt_or_eq_of_le (show a ≤ b by omega) with hlt | heq
    · have hpos : 0 < b - a := by omega
      have h1 : 0 ≤ (x - a) * (b - x) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ (b - a) * ((x - a) * (b - x)) := Int.mul_nonneg (by omega) h1
      have h3 : (b - x) * (-150 * b * b + 155 * b * D - 18 * D * D) +
                (x - a) * (-150 * b * b + 155 * b * D - 18 * D * D) ≤
                (b - a) * (-150 * x * x + 155 * x * D - 18 * D * D) := by
        have hbx' := Int.mul_le_mul_of_nonneg_left hba (show 0 ≤ b - x by omega)
        omega
      have h4 : (b - x) * (-150 * b * b + 155 * b * D - 18 * D * D) +
                (x - a) * (-150 * b * b + 155 * b * D - 18 * D * D) =
                (b - a) * (-150 * b * b + 155 * b * D - 18 * D * D) := by
        rw [← Int.add_mul]; have : (b - x) + (x - a) = b - a := by omega
        rw [this]
      rw [h4] at h3
      rcases Int.le_total (-150 * b * b + 155 * b * D - 18 * D * D)
          (-150 * x * x + 155 * x * D - 18 * D * D) with hle | hge
      · exact hle
      · rcases Int.lt_or_eq_of_le hge with hlt2 | heq2
        · have := Int.mul_lt_mul_of_pos_left hlt2 hpos; omega
        · omega
    · have hxb' : x = b := by omega
      rw [hxb']; exact Int.le_refl _
