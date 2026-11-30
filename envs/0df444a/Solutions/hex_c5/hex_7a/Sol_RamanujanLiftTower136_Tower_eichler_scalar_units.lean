-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.eichler_scalar_units
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:21.08549+00:00
-- url     : https://prove2.me/submissions/a511dd46-6201-45fd-8277-595c63933457

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
lemma norm_cover (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℤ, |(s - a)^2 + (s - a)*(t - b) - 4*(t - b)^2| < 1 := by
  rcases le_total s (1/2:ℚ) with hx0a | hx0b <;> rcases le_total t (1/2:ℚ) with hy0a | hy0b
  · rcases le_total s (1/4:ℚ) with hx1a | hx1b <;> rcases le_total t (1/4:ℚ) with hy1a | hy1b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (1/4:ℚ) with hx2a | hx2b <;> rcases le_total t (3/4:ℚ) with hy2a | hy2b
    · rcases le_total s (1/8:ℚ) with hx3a | hx3b <;> rcases le_total t (5/8:ℚ) with hy3a | hy3b
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx4a | hx4b <;> rcases le_total t (1/4:ℚ) with hy4a | hy4b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · rcases le_total s (7/8:ℚ) with hx5a | hx5b <;> rcases le_total t (3/8:ℚ) with hy5a | hy5b
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx6a | hx6b <;> rcases le_total t (3/4:ℚ) with hy6a | hy6b
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma F_inv_nat' (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq' : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat' 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma omega_integral : IsIntegral ℤ omega := by
  refine ⟨X^2 - X - C 4, ?_, ?_⟩
  · monicity!
  · simp [omega_eq']
    ext <;> simp [pow_two] <;> norm_num

def omegaO : OF := ⟨omega, omega_integral⟩

lemma coe_omegaO : ((omegaO : OF) : F) = ⟨1/2, 1/2⟩ := omega_eq'

lemma norm_isInt (z : OF) : ∃ n : ℤ, ((n : ℚ)) = QuadraticAlgebra.norm (z : F) := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) * star (z : F)) := z.2.mul h1
  rw [← algebraMap_norm_eq_mul_star] at h2
  have h3 : IsIntegral ℤ (QuadraticAlgebra.norm (z : F)) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma norm_ne_zero' (x : F) (hx : x ≠ 0) : QuadraticAlgebra.norm x ≠ 0 := by
  intro h
  have := algebraMap_norm_eq_mul_star x
  rw [h, map_zero] at this
  have hs : star x ≠ 0 := by
    intro h'; apply hx; simpa using congrArg star h'
  exact mul_ne_zero hx hs this.symm


lemma norm_mk (p q : ℚ) : QuadraticAlgebra.norm (⟨p, q⟩ : F) = p^2 - 17*q^2 := by
  rw [norm_def]; simp; ring

lemma coe_lin (A B : ℤ) : (((A : OF) + (B : OF) * omegaO : OF) : F) = ⟨A + B/2, B/2⟩ := by
  push_cast [coe_omegaO]
  ext <;> simp <;> ring

lemma euclid_step (q : F) : ∃ w : OF, |QuadraticAlgebra.norm (q - (w : F))| < 1 := by
  obtain ⟨p, qq⟩ := q
  set s' : ℚ := p - qq
  set t' : ℚ := 2*qq
  obtain ⟨a, b, hab⟩ := norm_cover (s' - ⌊s'⌋) (t' - ⌊t'⌋) (by linarith [Int.floor_le s'])
    (by linarith [Int.lt_floor_add_one s']) (by linarith [Int.floor_le t'])
    (by linarith [Int.lt_floor_add_one t'])
  refine ⟨((⌊s'⌋ + a : ℤ) : OF) + ((⌊t'⌋ + b : ℤ) : OF) * omegaO, ?_⟩
  rw [coe_lin]
  have : (⟨p, qq⟩ - ⟨((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2, ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ : F)
      = ⟨p - (((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2), qq - ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ := by
    ext <;> simp
  rw [this, norm_mk]
  convert hab using 2
  simp only [s', t']; push_cast; ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

noncomputable def intNorm (z : OF) : ℤ := (norm_isInt z).choose
lemma intNorm_spec (z : OF) : ((intNorm z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) :=
  (norm_isInt z).choose_spec

lemma natAbs_intNorm (z : OF) : (((intNorm z).natAbs : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Nat.cast_natAbs, Int.cast_abs, intNorm_spec]

lemma principal_of_ne_bot (I : Ideal OF) (hI : I ≠ ⊥) : ∃ y : OF, y ≠ 0 ∧ I = Ideal.span {y} := by
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ (intNorm y).natAbs = n := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, y, hy, hy0, rfl⟩
  obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hex
  refine ⟨y, hy0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩
  intro x hx
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  obtain ⟨w, hw⟩ := euclid_step ((x : F) / (y : F))
  have hz : x - w * y ∈ I := I.sub_mem hx (I.mul_mem_left w hyI)
  by_cases hz0 : x - w * y = 0
  · rw [Ideal.mem_span_singleton']; exact ⟨w, by linear_combination -hz0⟩
  · exfalso
    have hlt : (intNorm (x - w * y)).natAbs < Nat.find hex := by
      rw [← hyn]
      have hzF : ((x - w * y : OF) : F) = (y : F) * ((x : F) / (y : F) - (w : F)) := by
        push_cast; field_simp
      have : (((intNorm (x - w * y)).natAbs : ℕ) : ℚ) < (((intNorm y).natAbs : ℕ) : ℚ) := by
        rw [natAbs_intNorm, natAbs_intNorm, hzF, map_mul, abs_mul]
        have hpos : 0 < |QuadraticAlgebra.norm (y : F)| := abs_pos.2 (norm_ne_zero' _ hyF)
        calc |QuadraticAlgebra.norm (y : F)| * |QuadraticAlgebra.norm ((x : F) / (y : F) - (w : F))|
            < |QuadraticAlgebra.norm (y : F)| * 1 := by gcongr
          _ = _ := mul_one _
      exact_mod_cast this
    exact Nat.find_min hex hlt ⟨_, hz, hz0, rfl⟩


lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma tauPlus_mul (x y : F) : tauPlus (x * y) = tauPlus x * tauPlus y := by
  unfold tauPlus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tauMinus_mul (x y : F) : tauMinus (x * y) = tauMinus x * tauMinus y := by
  unfold tauMinus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tau_prod (x : F) : tauPlus x * tauMinus x = ((QuadraticAlgebra.norm x : ℚ) : ℝ) := by
  unfold tauPlus tauMinus; rw [norm_def]; push_cast
  linear_combination (-((x.im : ℝ) * x.im)) * sqrt17_sq

lemma tau_mk (a b : ℚ) : tauPlus (⟨a, b⟩ : F) = a + b * Real.sqrt 17 ∧
    tauMinus (⟨a, b⟩ : F) = a - b * Real.sqrt 17 := ⟨rfl, rfl⟩

lemma four_lt_sqrt17 : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

noncomputable def epsO : OF := ((3 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO
noncomputable def epsInv : OF := ((-5 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO

lemma coe_epsO : ((epsO : OF) : F) = ⟨4, 1⟩ := by
  unfold epsO; rw [coe_lin]; ext <;> norm_num

lemma coe_epsInv : ((epsInv : OF) : F) = ⟨-4, 1⟩ := by
  unfold epsInv; rw [coe_lin]; ext <;> norm_num

lemma epsO_unit : IsUnit epsO := by
  have h : epsO * epsInv = 1 := by
    apply NumberField.RingOfIntegers.ext
    push_cast [coe_epsO, coe_epsInv]
    ext <;> simp <;> norm_num
  exact ⟨⟨epsO, epsInv, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma idealAsModule_span (y u : OF) (hu : IsUnit u) :
    idealAsModule (Ideal.span {y}) = principalIdeal ((u : F) * (y : F)) := by
  unfold idealAsModule principalIdeal
  have h1 : (algebraMap OF F '' (Ideal.span {y} : Set OF)) =
      (Algebra.linearMap OF F) '' (Submodule.span OF {y} : Set OF) := rfl
  rw [h1, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Set.image_singleton]
  have h2 : (u : F) * (y : F) = u • (Algebra.linearMap OF F y) := by
    rw [Algebra.smul_def]; rfl
  rw [h2, Submodule.span_singleton_smul_eq hu]

theorem ncn_one : narrowClassOne := by
  intro I hI
  obtain ⟨y, hy0, rfl⟩ := principal_of_ne_bot I hI
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨((-1 : OF) : F) * (y : F), ?_, idealAsModule_span y (-1) isUnit_one.neg⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((-epsO : OF) : F) * (y : F), ?_, idealAsModule_span y (-epsO) epsO_unit.neg⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((epsO : OF) : F) * (y : F), ?_, idealAsModule_span y epsO epsO_unit⟩
    rw [coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((1 : OF) : F) * (y : F), ?_, idealAsModule_span y 1 isUnit_one⟩
    rw [show ((1 : OF) : F) = 1 from rfl, one_mul]; exact ⟨hp, hm⟩

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma int_of_17sq (q : ℚ) (K : ℤ) (h : 17 * q^2 = K) : ∃ k : ℤ, (k : ℚ) = q := by
  have hI : IsIntegral ℤ (17 * q) := by
    have e : (17 * q)^2 = algebraMap ℤ ℚ (17 * K) := by
      simp; linear_combination 17 * h
    exact IsIntegral.of_pow (n := 2) two_pos (by rw [e]; exact isIntegral_algebraMap)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  simp at hk
  have hk2 : k^2 = 17 * K := by
    have : ((k^2 : ℤ) : ℚ) = ((17 * K : ℤ) : ℚ) := by push_cast; rw [hk, ← h]; ring
    exact_mod_cast this
  have hd : (17 : ℤ) ∣ k := by
    have hp : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    exact hp.dvd_of_dvd_pow (n := 2) ⟨K, hk2⟩
  obtain ⟨j, rfl⟩ := hd
  exact ⟨j, by push_cast at hk; linarith⟩

lemma trace_isInt (z : OF) : ∃ m : ℤ, (m : ℚ) = 2 * (z : F).re := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) + star (z : F)) := z.2.add h1
  have he : (z : F) + star (z : F) = algebraMap ℚ F (2 * (z : F).re) := by
    ext <;> simp <;> ring
  rw [he] at h2
  have h3 : IsIntegral ℤ (2 * (z : F).re) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma OF_coords (z : OF) : ∃ u v : ℤ, (z : F) = ⟨u + v/2, v/2⟩ := by
  obtain ⟨m, hm⟩ := trace_isInt z
  obtain ⟨n, hn⟩ := norm_isInt z
  rw [norm_def] at hn; simp at hn
  obtain ⟨k, hk⟩ := int_of_17sq (2 * (z : F).im) (m^2 - 4*n) (by push_cast; rw [hm, hn]; ring)
  have hrel : m^2 - 17 * k^2 = 4 * n := by
    have : ((m^2 - 17*k^2 : ℤ) : ℚ) = ((4*n : ℤ) : ℚ) := by push_cast; rw [hm, hk, hn]; ring
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j := by
    rcases Int.emod_two_eq_zero_or_one (m - k) with h | h
    · exact ⟨(m - k) / 2, by omega⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j + 1 := ⟨(m - k) / 2, by omega⟩
      have hm' : m = k + 2*j + 1 := by omega
      subst hm'
      have h' : 4*(j*k + j^2 + j - 4*k^2) + 2*k + 1 = 4*n := by linear_combination hrel
      generalize j*k + j^2 + j - 4*k^2 = A at h'
      omega
  refine ⟨j, k, ?_⟩
  ext
  · simp; have : (m : ℚ) - k = 2 * j := by exact_mod_cast hj
    linarith
  · simp; linarith


noncomputable def cu (z : OF) : ℤ := (OF_coords z).choose
noncomputable def cv (z : OF) : ℤ := (OF_coords z).choose_spec.choose
lemma c_spec (z : OF) : (z : F) = ⟨cu z + cv z / 2, cv z / 2⟩ :=
  (OF_coords z).choose_spec.choose_spec

lemma coords_eq (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u ∧ cv z = v := by
  have h' := (c_spec z).symm.trans h
  rw [QuadraticAlgebra.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have e2 : (cv z : ℚ) = v := by linarith
  have e1 : (cu z : ℚ) = u := by linarith
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

lemma coe_mk_OF (u v : ℤ) : (((u : OF) + (v : OF) * omegaO : OF) : F) = ⟨u + v/2, v/2⟩ := by
  rw [coe_lin]

lemma OF_eq_lin (z : OF) : z = (cu z : OF) + (cv z : OF) * omegaO := by
  apply NumberField.RingOfIntegers.ext; rw [coe_lin, c_spec]

lemma cu_add (z w : OF) : cu (z + w) = cu z + cu w ∧ cv (z + w) = cv z + cv w := by
  apply coords_eq; rw [show ((z + w : OF) : F) = (z : F) + (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_mul (z w : OF) : cu (z * w) = cu z * cu w + 4 * cv z * cv w ∧
    cv (z * w) = cu z * cv w + cv z * cu w + cv z * cv w := by
  apply coords_eq; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_one : cu 1 = 1 ∧ cv 1 = 0 := by
  apply coords_eq; ext <;> simp

lemma cu_zero : cu 0 = 0 ∧ cv 0 = 0 := by
  apply coords_eq; ext <;> simp

noncomputable def toZMod (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) : OF →+* ZMod p where
  toFun z := (cu z : ZMod p) + (cv z : ZMod p) * s
  map_one' := by simp [cu_one.1, cu_one.2]
  map_zero' := by simp [cu_zero.1, cu_zero.2]
  map_add' z w := by simp [(cu_add z w).1, (cu_add z w).2]; ring
  map_mul' z w := by
    simp [(cu_mul z w).1, (cu_mul z w).2]
    linear_combination (-(cv z : ZMod p) * cv w) * hs

lemma toZMod_apply (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) (z : OF) :
    toZMod p s hs z = (cu z : ZMod p) + (cv z : ZMod p) * s := rfl

lemma norm_coords (z : OF) : QuadraticAlgebra.norm (z : F) = (cu z)^2 + cu z * cv z - 4 * (cv z)^2 := by
  rw [c_spec z, norm_mk]; ring

lemma isUnit_of_mul_one (z w : OF) (h : z * w = 1) : IsUnit z :=
  ⟨⟨z, w, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma isUnit_of_norm (z : OF) (h : QuadraticAlgebra.norm (z : F) = 1 ∨ QuadraticAlgebra.norm (z : F) = -1) :
    IsUnit z := by
  let w : OF := ((cu z + cv z : ℤ) : OF) + ((-cv z : ℤ) : OF) * omegaO
  have hw : (z : F) * (w : F) = ⟨QuadraticAlgebra.norm (z : F), 0⟩ := by
    rw [norm_coords, coe_lin, c_spec z]; ext <;> simp <;> ring
  rcases h with h | h
  · refine isUnit_of_mul_one z w ?_
    apply NumberField.RingOfIntegers.ext; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, hw, h]; rfl
  · refine isUnit_of_mul_one z (-w) ?_
    apply NumberField.RingOfIntegers.ext
    rw [show ((z * -w : OF) : F) = -((z : F) * (w : F)) by push_cast; ring, hw, h]
    ext <;> simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma exists_root (p : ℕ) (hp : admissible p) : ∃ s : ℕ, s < p ∧ (((s : ℤ))^2 - s - 4) % (p : ℤ) = 0 := by
  obtain ⟨hpr, hp17⟩ := hp
  have := Fact.mk hpr
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp17
  have h17 : IsSquare ((17 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2]
    have : ((p : ℕ) : ZMod 17) = 1 := by
      rw [← ZMod.natCast_mod, hp17]; simp
    rw [this]; exact ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := h17
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hpr.two_le
    interval_cases p <;> simp_all
  set s0 : ZMod p := (1 + t) / 2
  have hs0 : s0^2 - s0 - 4 = 0 := by
    simp only [s0]; field_simp; push_cast at ht; linear_combination -ht
  refine ⟨s0.val, ZMod.val_lt s0, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [ZMod.natCast_zmod_val]; exact hs0

lemma smallerRoot_spec (p : ℕ) (hp : admissible p) :
    smallerRoot p < p ∧ (((smallerRoot p : ℤ))^2 - smallerRoot p - 4) % (p : ℤ) = 0 := by
  obtain ⟨s, hs, hroot⟩ := exists_root p hp
  set S := (Finset.range p).filter (fun (s : ℕ) => ((s : ℤ)^2 - (s : ℤ) - 4) % (p : ℤ) = 0)
  have hne : S.Nonempty := ⟨s, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hroot⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hmS : m ∈ S := Finset.mem_of_min hm
  have : smallerRoot p = m := by
    unfold smallerRoot; rw [show ((Finset.range p).filter _).min = (m : WithTop ℕ) from hm]; rfl
  rw [this]; simp only [S, Finset.mem_filter, Finset.mem_range] at hmS; exact hmS


lemma root_zmod (p : ℕ) (hp : admissible p) :
    ((smallerRoot p : ZMod p))^2 - (smallerRoot p : ZMod p) - 4 = 0 := by
  have h := (smallerRoot_spec p hp).2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at this; exact this

noncomputable def redP (p : ℕ) (hp : admissible p) : OF →+* ZMod p :=
  toZMod p (smallerRoot p) (root_zmod p hp)

lemma coe_natOF (n : ℕ) : ((n : OF) : F) = (n : F) := by push_cast; rfl

lemma p_mem_P (p : ℕ) : (p : OF) ∈ P p :=
  Ideal.subset_span (Or.inl (by simp))

lemma omega_sub_mem_P (p : ℕ) : omegaO - (smallerRoot p : OF) ∈ P p :=
  Ideal.subset_span (Or.inr (by
    rw [map_sub, map_natCast]; rfl))

lemma cu_nat (n : ℕ) : cu (n : OF) = n ∧ cv (n : OF) = 0 := by
  apply coords_eq; rw [coe_natOF]; ext <;> simp

lemma cu_omega_sub (s : ℕ) : cu (omegaO - (s : OF)) = -s ∧ cv (omegaO - (s : OF)) = 1 := by
  apply coords_eq
  rw [show ((omegaO - (s : OF) : OF) : F) = (omegaO : F) - ((s : OF) : F) from rfl, coe_natOF, coe_omegaO]
  ext <;> simp; ring

lemma P_le_ker (p : ℕ) (hp : admissible p) : P p ≤ RingHom.ker (redP p hp) := by
  unfold P; rw [Ideal.span_le]
  rintro x (hx | hx)
  · have : x = (p : OF) := by
      apply NumberField.RingOfIntegers.ext; rw [coe_natOF]; exact hx
    subst this
    show toZMod p _ _ (p : OF) = 0
    rw [toZMod_apply, (cu_nat p).1, (cu_nat p).2]; simp
  · have : x = omegaO - (smallerRoot p : OF) := by
      apply NumberField.RingOfIntegers.ext
      rw [show ((omegaO - (smallerRoot p : OF) : OF) : F) = (omegaO : F) - ((smallerRoot p : OF) : F) from rfl,
        coe_natOF]; exact hx
    subst this
    show toZMod p _ _ _ = 0
    rw [toZMod_apply, (cu_omega_sub _).1, (cu_omega_sub _).2]; simp

lemma mem_P_of (p : ℕ) (hp : admissible p) (x : OF) (hx : redP p hp x = 0) : x ∈ P p := by
  have hx' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by
    push_cast; exact hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hx'
  have e : x = (k : OF) * (p : OF) + (cv x : OF) * (omegaO - (smallerRoot p : OF)) := by
    conv_lhs => rw [OF_eq_lin x]
    have : (cu x : OF) = (p : OF) * k - (cv x : OF) * (smallerRoot p : OF) := by
      have : cu x = p * k - cv x * smallerRoot p := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (p_mem_P p)) (Ideal.mul_mem_left _ _ (omega_sub_mem_P p))

lemma one_not_mem_P (p : ℕ) (hp : admissible p) : (1 : OF) ∉ P p := by
  intro h
  have := P_le_ker p hp h
  rw [RingHom.mem_ker, map_one] at this
  have : Fact (1 < p) := ⟨hp.1.one_lt⟩
  exact one_ne_zero (by assumption : (1 : ZMod p) = 0)

lemma P_ne_bot (p : ℕ) (hp : admissible p) : P p ≠ ⊥ := by
  intro h
  have := p_mem_P p
  rw [h, Ideal.mem_bot] at this
  have h0 : ((p : OF) : F) = 0 := by rw [this]; rfl
  rw [coe_natOF] at h0
  have : (p : F) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  exact this h0


noncomputable def Nz (z : OF) : ℤ := (cu z)^2 + cu z * cv z - 4 * (cv z)^2

lemma Nz_cast (z : OF) : ((Nz z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) := by
  rw [norm_coords, Nz]; push_cast; ring

lemma Nz_mul (z w : OF) : Nz (z * w) = Nz z * Nz w := by
  have : ((Nz (z * w) : ℤ) : ℚ) = ((Nz z * Nz w : ℤ) : ℚ) := by
    push_cast; rw [Nz_cast, Nz_cast, Nz_cast, show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, map_mul]
  exact_mod_cast this

lemma tp_assoc (y : OF) (hy0 : y ≠ 0) : ∃ u : OF, IsUnit u ∧ totallyPositive ((u * y : OF) : F) := by
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  have cm : ∀ u : OF, ((u * y : OF) : F) = (u : F) * (y : F) := fun u => rfl
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨-1, isUnit_one.neg, ?_⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨-epsO, epsO_unit.neg, ?_⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨epsO, epsO_unit, ?_⟩
    rw [cm, coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul]; exact ⟨hp, hm⟩

lemma tp_norm_pos (z : OF) (hz : totallyPositive (z : F)) : 0 < Nz z := by
  have h := tau_prod (z : F)
  rw [← Nz_cast] at h
  have : (0 : ℝ) < ((Nz z : ℚ) : ℝ) := by rw [← h]; exact mul_pos hz.1 hz.2
  exact_mod_cast this

lemma isUnit_of_Nz_one (z : OF) (h : Nz z = 1) : IsUnit z := by
  apply isUnit_of_norm; left; rw [← Nz_cast, h]; simp

lemma prime_gen (p : ℕ) (hp : admissible p) :
    ∃ π : OF, totallyPositive (π : F) ∧ P p = Ideal.span {π} ∧ Nz π = p := by
  obtain ⟨y, hy0, hy⟩ := principal_of_ne_bot (P p) (P_ne_bot p hp)
  obtain ⟨u, hu, htp⟩ := tp_assoc y hy0
  refine ⟨u * y, htp, by rw [hy, Ideal.span_singleton_mul_left_unit hu], ?_⟩
  set π := u * y
  have hPπ : P p = Ideal.span {π} := by rw [hy, Ideal.span_singleton_mul_left_unit hu]
  have hpos := tp_norm_pos π htp
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (hPπ ▸ p_mem_P p)
  have hNp : Nz γ * Nz π = (p : ℤ)^2 := by
    rw [← Nz_mul, hγ]; unfold Nz; rw [(cu_nat p).1, (cu_nat p).2]; ring
  have hγpos : 0 < Nz γ := by
    by_contra hneg; push Not at hneg
    have : Nz γ * Nz π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    nlinarith [hp.1.pos]
  have hdvd : (Nz π).natAbs ∣ p^2 := by
    have : (Nz π) ∣ (p : ℤ)^2 := ⟨Nz γ, by rw [← hNp]; ring⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp.1).1 hdvd
  have hNπ : Nz π = (p : ℤ)^i := by
    have : ((Nz π).natAbs : ℤ) = Nz π := Int.natAbs_of_nonneg hpos.le
    rw [← this, hieq]; push_cast; ring
  interval_cases i
  · exfalso
    apply one_not_mem_P p hp
    rw [hPπ, Ideal.span_singleton_eq_top.2 (isUnit_of_Nz_one π (by simpa using hNπ))]; trivial
  · simpa using hNπ
  · exfalso
    have hγ1 : Nz γ = 1 := by
      have hp0 : (p : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne_zero)
      rw [hNπ] at hNp
      have := mul_right_cancel₀ hp0 (hNp.trans (one_mul _).symm)
      exact this
    have hγu := isUnit_of_Nz_one γ hγ1
    -- then P = span {p}
    have hPp : P p = Ideal.span {(p : OF)} := by
      rw [hPπ, ← hγ, Ideal.span_singleton_mul_left_unit hγu]
    have hm := omega_sub_mem_P p
    rw [hPp, Ideal.mem_span_singleton'] at hm
    obtain ⟨δ, hδ⟩ := hm
    have h1 := (cu_mul δ (p : OF)).2
    rw [hδ, (cu_omega_sub _).2, (cu_nat p).1, (cu_nat p).2] at h1
    have : (p : ℤ) ∣ 1 := ⟨cv δ, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.1.one_lt
    omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma coe_mulOF (a b : OF) : ((a * b : OF) : F) = (a : F) * (b : F) := rfl

lemma epsO_mul_inv : epsO * epsInv = 1 := by
  apply NumberField.RingOfIntegers.ext
  rw [show ((epsO * epsInv : OF) : F) = (epsO : F) * (epsInv : F) from rfl, coe_epsO, coe_epsInv]
  ext <;> simp <;> norm_num

noncomputable def epsU : OFˣ :=
  ⟨epsO * epsO, epsInv * epsInv,
    by rw [show epsO * epsO * (epsInv * epsInv) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul],
    by rw [show epsInv * epsInv * (epsO * epsO) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul]⟩

noncomputable def EE : ℝ := 33 + 8 * Real.sqrt 17
noncomputable def EE' : ℝ := 33 - 8 * Real.sqrt 17

lemma EE_mul : EE * EE' = 1 := by
  unfold EE EE'; nlinarith [sqrt17_sq]
lemma EE_pos : 0 < EE := by unfold EE; positivity
lemma EE'_pos : 0 < EE' := by
  have := EE_mul; have := EE_pos; nlinarith
lemma EE'_eq : EE' = EE⁻¹ := by
  exact eq_inv_of_mul_eq_one_right EE_mul

lemma tau_epsU : tauPlus ((epsU : OF) : F) = EE ∧ tauMinus ((epsU : OF) : F) = EE' := by
  show tauPlus ((epsO * epsO : OF) : F) = EE ∧ tauMinus ((epsO * epsO : OF) : F) = EE'
  rw [show ((epsO * epsO : OF) : F) = (epsO : F) * (epsO : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_inv : tauPlus (((epsU⁻¹ : OFˣ) : OF) : F) = EE' ∧ tauMinus (((epsU⁻¹ : OFˣ) : OF) : F) = EE := by
  show tauPlus ((epsInv * epsInv : OF) : F) = EE' ∧ tauMinus ((epsInv * epsInv : OF) : F) = EE
  rw [show ((epsInv * epsInv : OF) : F) = (epsInv : F) * (epsInv : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_zpow (k : ℤ) : tauPlus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ k ∧
    tauMinus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ (-k) := by
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU.1, tau_epsU.2, EE'_eq]
    constructor
    · rw [zpow_add_one₀ EE_pos.ne']
    · rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring, zpow_sub_one₀ EE_pos.ne']
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU_inv.1, tau_epsU_inv.2, EE'_eq]
    constructor
    · rw [zpow_sub_one₀ EE_pos.ne']
    · rw [show -(-(i : ℤ) - 1) = -(-(i : ℤ)) + 1 by ring, zpow_add_one₀ EE_pos.ne']


lemma one_lt_EE : 1 < EE := by unfold EE; have : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _; linarith

lemma balanced_exists (p : ℕ) (hp : admissible p) : ∃ x : OF, x ∈ P p ∧ Nz x = p ∧
    0 < tauPlus (x : F) ∧ 0 < tauMinus (x : F) ∧ EE' * p ≤ tauPlus (x : F) ^ 2 ∧
    tauPlus (x : F) ^ 2 ≤ EE * p := by
  obtain ⟨π, htp, hP, hN⟩ := prime_gen p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (π : F) * tauMinus (π : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  set A0 := tauPlus (π : F)
  set B0 := tauMinus (π : F)
  have hA0 := htp.1
  have hB0 := htp.2
  set r := A0^2 * EE / p with hr
  have hrpos : 0 < r := by have := EE_pos; positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hrpos (one_lt_pow₀ one_lt_EE two_ne_zero)
  set u := EE ^ n with hu
  have hupos : 0 < u := zpow_pos EE_pos n
  have e1 : (EE^2)^n = u^2 := by
    rw [hu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : (EE^2)^(n+1) = u^2 * EE^2 := by
    rw [zpow_add_one₀ (pow_pos EE_pos 2).ne', e1]
  rw [e1] at hn1; rw [e2] at hn2
  let x : OF := ((epsU ^ (-n) : OFˣ) : OF) * π
  have hxP : x ∈ P p := Ideal.mul_mem_left _ _ (hP ▸ Ideal.mem_span_singleton_self π)
  have htx : tauPlus (x : F) = u⁻¹ * A0 ∧ tauMinus (x : F) = u * B0 := by
    rw [coe_mulOF, tauPlus_mul, tauMinus_mul, (tau_epsU_zpow (-n)).1, (tau_epsU_zpow (-n)).2,
      neg_neg, zpow_neg]
    exact ⟨rfl, rfl⟩
  refine ⟨x, hxP, ?_, ?_, ?_, ?_, ?_⟩
  · have h := tau_prod (x : F)
    rw [← Nz_cast, htx.1, htx.2] at h
    have : ((Nz x : ℚ) : ℝ) = (p : ℝ) := by
      rw [← h, ← hAB]; field_simp
    exact_mod_cast this
  · rw [htx.1]; positivity
  · rw [htx.2]; positivity
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : EE' * p * u^2 ≤ (u⁻¹ * A0)^2 * u^2 := by
      rw [key, hr']; nlinarith [EE'_pos]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : (u⁻¹ * A0)^2 * u^2 ≤ EE * p * u^2 := by
      rw [key, hr']
      have : r * EE' ≤ u^2 * EE := by
        have := mul_le_mul_of_nonneg_right hn2.le EE'_pos.le
        calc r * EE' ≤ u^2 * EE^2 * EE' := this
          _ = u^2 * EE * (EE * EE') := by ring
          _ = u^2 * EE := by rw [hE, mul_one]
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)


lemma tau_coords (z : OF) : tauPlus (z : F) = (cu z + cv z / 2 : ℝ) + (cv z / 2 : ℝ) * Real.sqrt 17 ∧
    tauMinus (z : F) = (cu z + cv z / 2 : ℝ) - (cv z / 2 : ℝ) * Real.sqrt 17 := by
  rw [c_spec z, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; exact ⟨rfl, rfl⟩

lemma redP_apply (p : ℕ) (hp : admissible p) (z : OF) :
    redP p hp z = (cu z : ZMod p) + (cv z : ZMod p) * (smallerRoot p : ZMod p) := rfl

lemma test_of_balanced (p : ℕ) (hp : admissible p) (x : OF) (hxP : x ∈ P p) (hN : Nz x = p)
    (hA : 0 < tauPlus (x : F)) (hB : 0 < tauMinus (x : F)) (h1 : EE' * p ≤ tauPlus (x : F) ^ 2)
    (h2 : tauPlus (x : F) ^ 2 ≤ EE * p) : generatorTest p (smallerRoot p) (cu x, cv x) := by
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nz] using hN
  · have : (0 : ℝ) < 2 * cu x + cv x := by linarith
    exact_mod_cast this
  · have hsum : ((2 * cu x + cv x : ℤ) : ℝ) = tauPlus (x : F) + tauMinus (x : F) := by
      rw [tA, tB]; push_cast; ring
    have : ((2 * cu x + cv x : ℤ) : ℝ)^2 ≤ ((68 * p : ℤ) : ℝ) := by
      rw [hsum]; push_cast
      set A := tauPlus (x : F); set B := tauMinus (x : F)
      have hEsum : EE + EE' = 66 := by unfold EE EE'; ring
      have hE := EE_mul
      have q1 : (A^2 - EE * p) * (A^2 - EE' * p) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have q2 : A^2 * (A^2 + B^2 - 66 * (A * B)) ≤ 0 := by
        have : (A^2 - EE * p) * (A^2 - EE' * p) = A^4 - (EE + EE') * p * A^2 + (EE * EE') * p^2 := by ring
        rw [this, hEsum, hE, ← hAB] at q1
        nlinarith [q1]
      have q3 : A^2 + B^2 - 66 * (A * B) ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 < A^2 * (A^2 + B^2 - 66 * (A * B)) := mul_pos (by positivity) hc
        linarith
      nlinarith [q3, hAB]
    exact_mod_cast this
  · have hz : redP p hp x = 0 := P_le_ker p hp hxP
    rw [redP_apply] at hz
    have hz' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz')

lemma box_of_test (p s : ℕ) (a b : ℤ) (h : generatorTest p s (a, b)) :
    a ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) ∧
    b ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) := by
  obtain ⟨hN, hpos, hsq, -⟩ := h
  simp only at hN hpos hsq
  set c : ℤ := ⌈Real.sqrt p⌉
  have hc : (p : ℤ) ≤ c^2 := by
    have h1 : Real.sqrt p ≤ (c : ℝ) := Int.le_ceil _
    have h2 : (p : ℝ) ≤ (c : ℝ)^2 := by
      calc (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c : ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact_mod_cast h2
  have hc0 : 0 ≤ c := Int.ceil_nonneg (Real.sqrt_nonneg _)
  have hb : b^2 ≤ (2*c)^2 := by nlinarith
  have hs : (2*a+b)^2 ≤ (9*c)^2 := by nlinarith
  have hb' := abs_le_of_sq_le_sq' hb (by linarith)
  have hs' := abs_le_of_sq_le_sq' hs (by linarith)
  simp only [Finset.mem_Icc]
  constructor <;> constructor <;> omega

lemma balancedCoordinates_spec (p : ℕ) (hp : admissible p) :
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  obtain ⟨x, hxP, hN, hA, hB, h1, h2⟩ := balanced_exists p hp
  have ht := test_of_balanced p hp x hxP hN hA hB h1 h2
  have hbox := box_of_test p (smallerRoot p) (cu x) (cv x) ht
  unfold balancedCoordinates
  simp only
  set pairs := ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
    (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).filter (generatorTest p (smallerRoot p))
  have hmem : (cu x, cv x) ∈ pairs := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_product.2 ⟨hbox.1, hbox.2⟩, ht⟩
  have hne : pairs.toList.mergeSort pairLex ≠ [] := by
    intro h
    have : (cu x, cv x) ∈ pairs.toList.mergeSort pairLex := by
      rw [List.mem_mergeSort, Finset.mem_toList]; exact hmem
    rw [h] at this; simp at this
  obtain ⟨hd, tl, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhd : hd ∈ pairs := by
    have : hd ∈ pairs.toList.mergeSort pairLex := by rw [hl]; simp
    rw [List.mem_mergeSort, Finset.mem_toList] at this; exact this
  rw [hl]; simp only [List.headD_cons]
  simp only [pairs, Finset.mem_filter] at hhd
  exact hhd.2


theorem balanced_arith (p : ℕ) (hp : admissible p) :
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  have hT := balancedCoordinates_spec p hp
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have hT' : generatorTest p (smallerRoot p) (a, b) := hT
  obtain ⟨hN, hpos, hsq, hmod⟩ := hT'
  simp only at hN hpos hsq hmod
  let x : OF := (a : OF) + (b : OF) * omegaO
  have hxF : (x : F) = primeGenerator p := by
    show (((a : OF) + (b : OF) * omegaO : OF) : F) = _
    unfold primeGenerator; push_cast; rfl
  have hcx : cu x = a ∧ cv x = b := coords_eq x a b (coe_lin a b)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast]
    have : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    rw [this]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  rw [hcx.1, hcx.2] at tA tB
  have hsumR : tauPlus (x : F) + tauMinus (x : F) = ((2 * a + b : ℤ) : ℝ) := by
    rw [tA, tB]; push_cast; ring
  have hsum_pos : 0 < tauPlus (x : F) + tauMinus (x : F) := by
    rw [hsumR]; exact_mod_cast hpos
  have hApos : 0 < tauPlus (x : F) := by
    by_contra h; push Not at h
    have : tauMinus (x : F) > 0 := by linarith
    nlinarith
  have hBpos : 0 < tauMinus (x : F) := by
    by_contra h; push Not at h
    nlinarith
  rw [← hxF]
  refine ⟨⟨hApos, hBpos⟩, ?_, ?_, hT⟩
  · -- principal ideal
    obtain ⟨π, htp, hP, hNπ⟩ := prime_gen p hp
    have hxP : x ∈ P p := by
      apply mem_P_of p hp
      rw [redP_apply, hcx.1, hcx.2]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * smallerRoot p) p).2
        (Int.dvd_of_emod_eq_zero hmod)
      push_cast at this; exact this
    rw [hP, Ideal.mem_span_singleton'] at hxP
    obtain ⟨γ, hγ⟩ := hxP
    have hNx : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    have hγ1 : Nz γ = 1 := by
      have := Nz_mul γ π
      rw [hγ, hNx, hNπ] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have := mul_right_cancel₀ hp0 (this.symm.trans (one_mul _).symm)
      exact this
    have hspan : P p = Ideal.span {x} := by
      rw [hP, ← hγ, Ideal.span_singleton_mul_left_unit (isUnit_of_Nz_one γ hγ1)]
    rw [hspan, idealAsModule_span x 1 isUnit_one]
    congr 1; rw [show ((1 : OF) : F) = 1 from rfl, one_mul]
  · -- bounds
    have hsq' : (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := by
      rw [hsumR]; exact_mod_cast hsq
    have hs17 := sqrt17_sq
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpR.le
    have hsp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    have h17pos : 0 < Real.sqrt 17 := by positivity
    have hinv : (4 + Real.sqrt 17)⁻¹ = Real.sqrt 17 - 4 := by
      exact (eq_inv_of_mul_eq_one_right (by nlinarith)).symm
    rw [hinv]
    have hle : tauPlus (x : F) + tauMinus (x : F) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      calc (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := hsq'
        _ = (2 * Real.sqrt 17 * Real.sqrt p)^2 := by rw [mul_pow, mul_pow, hs17, hsp]; ring
    have key : ∀ A B : ℝ, 0 < A → 0 < B → A * B = p → A + B ≤ 2 * Real.sqrt 17 * Real.sqrt p →
        (Real.sqrt 17 - 4) * Real.sqrt p ≤ A ∧ A ≤ (4 + Real.sqrt 17) * Real.sqrt p := by
      intro A B hA hB hAB' hle'
      have q : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p) ≤ 0 := by
        have e : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p)
            = A * (A + B - 2 * Real.sqrt 17 * Real.sqrt p) := by
          have : (4 + Real.sqrt 17) * (Real.sqrt 17 - 4) = 1 := by nlinarith
          linear_combination (Real.sqrt p)^2 * this + hsp - hAB'
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
      have h4 : 4 < Real.sqrt 17 := four_lt_sqrt17
      constructor
      · by_contra hc; push Not at hc
        have : A - (4 + Real.sqrt 17) * Real.sqrt p < 0 := by nlinarith
        nlinarith
      · by_contra hc; push Not at hc
        have : A - (Real.sqrt 17 - 4) * Real.sqrt p > 0 := by nlinarith
        nlinarith
    intro y hy
    rcases hy with rfl | hy
    · exact key _ _ hApos hBpos hAB hle
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact key _ _ hBpos hApos (by rw [mul_comm]; exact hAB) (by linarith)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma Nz_unit (w : OF) (hw : IsUnit w) : Nz w = 1 ∨ Nz w = -1 := by
  obtain ⟨u, rfl⟩ := hw
  have h : Nz (u : OF) * Nz ((u⁻¹ : OFˣ) : OF) = 1 := by
    rw [← Nz_mul, Units.mul_inv]
    unfold Nz; rw [cu_one.1, cu_one.2]; ring
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma tau_prod_Nz (z : OF) : tauPlus (z : F) * tauMinus (z : F) = (Nz z : ℝ) := by
  rw [tau_prod, ← Nz_cast]; push_cast; rfl

lemma unit_small (w : OF) (hw : IsUnit w) (h1 : 1 ≤ tauPlus (w : F)) (h2 : tauPlus (w : F) < 4 + Real.sqrt 17) :
    w = 1 := by
  have hN := Nz_unit w hw
  have hprod := tau_prod_Nz w
  obtain ⟨tA, tB⟩ := tau_coords w
  set A := tauPlus (w : F)
  set B := tauMinus (w : F)
  have hs := four_lt_sqrt17
  have hs5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hBabs : |B| ≤ 1 := by
    have hAp : 0 < A := by linarith
    have : |A * B| = 1 := by rw [hprod]; rcases hN with h | h <;> simp [h]
    rw [abs_mul, abs_of_pos hAp] at this
    have : |B| = 1 / A := by field_simp; linarith
    rw [this, div_le_one hAp]; exact h1
  have hB1 := (abs_le.1 hBabs)
  have hdiff : A - B = (cv w : ℝ) * Real.sqrt 17 := by rw [tA, tB]; ring
  have hsum : A + B = 2 * (cu w : ℝ) + cv w := by rw [tA, tB]; ring
  have hv0 : 0 ≤ cv w := by
    have : (0 : ℝ) ≤ (cv w : ℝ) * Real.sqrt 17 := by rw [← hdiff]; linarith
    have := nonneg_of_mul_nonneg_left this (by positivity)
    exact_mod_cast this
  have hv2 : cv w ≤ 2 := by
    by_contra hc; push Not at hc
    have : (3 : ℝ) ≤ cv w := by exact_mod_cast hc
    nlinarith
  have hu1 : -1 ≤ cu w := by
    have : (-1 : ℝ) ≤ cu w := by nlinarith
    exact_mod_cast this
  have hu4 : cu w ≤ 4 := by
    have : (cu w : ℝ) ≤ 4.5 := by nlinarith
    have : (cu w : ℝ) < 5 := by linarith
    have : cu w < 5 := by exact_mod_cast this
    omega
  have hNd : Nz w = (cu w)^2 + cu w * cv w - 4 * (cv w)^2 := rfl
  have key : cu w = 1 ∧ cv w = 0 := by
    interval_cases hcv : cv w <;> interval_cases hcu : cu w <;> simp_all (config := {decide := true})
    all_goals (first | linarith | norm_num at h1 h2)
  apply NumberField.RingOfIntegers.ext
  rw [c_spec w, key.1, key.2]; ext <;> simp


noncomputable def epsU1 : OFˣ :=
  ⟨epsO, epsInv, epsO_mul_inv, by rw [mul_comm]; exact epsO_mul_inv⟩

lemma tau_epsU1 : tauPlus ((epsU1 : OF) : F) = 4 + Real.sqrt 17 ∧ tauMinus ((epsU1 : OF) : F) = 4 - Real.sqrt 17 := by
  show tauPlus (epsO : F) = _ ∧ tauMinus (epsO : F) = _
  rw [coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; constructor <;> ring

lemma tau_epsU1_inv : tauPlus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 + Real.sqrt 17)⁻¹ ∧
    tauMinus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 - Real.sqrt 17)⁻¹ := by
  show tauPlus (epsInv : F) = _ ∧ tauMinus (epsInv : F) = _
  rw [coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast
  have h17 := sqrt17_sq
  have hs := four_lt_sqrt17
  constructor
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith

lemma tau_epsU1_zpow (k : ℤ) : tauPlus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 + Real.sqrt 17) ^ k ∧
    tauMinus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 - Real.sqrt 17) ^ k := by
  have hs := four_lt_sqrt17
  have hne1 : (4 + Real.sqrt 17) ≠ 0 := by positivity
  have hne2 : (4 - Real.sqrt 17) ≠ 0 := by intro h; linarith
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1.1, tau_epsU1.2,
      zpow_add_one₀ hne1, zpow_add_one₀ hne2]
    exact ⟨rfl, rfl⟩
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1_inv.1,
      tau_epsU1_inv.2, zpow_sub_one₀ hne1, zpow_sub_one₀ hne2]
    exact ⟨rfl, rfl⟩

lemma unit_structure (w : OFˣ) : ∃ k : ℤ, (w : OF) = ((epsU1 ^ k : OFˣ) : OF) ∨
    (w : OF) = -((epsU1 ^ k : OFˣ) : OF) := by
  have hN := Nz_unit (w : OF) w.isUnit
  have hprod := tau_prod_Nz (w : OF)
  have hA0 : tauPlus ((w : OF) : F) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; rcases hN with h' | h' <;> rw [h'] at hprod <;> norm_num at hprod
  have hs := four_lt_sqrt17
  have he : 1 < 4 + Real.sqrt 17 := by linarith
  have main : ∀ w' : OFˣ, 0 < tauPlus ((w' : OF) : F) → ∃ k : ℤ, (w' : OF) = ((epsU1 ^ k : OFˣ) : OF) := by
    intro w' hpos
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hpos he
    refine ⟨k, ?_⟩
    have hz : ((w' * epsU1 ^ (-k) : OFˣ) : OF) = 1 := by
      apply unit_small _ (Units.isUnit _)
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [le_mul_inv_iff₀ (zpow_pos (by linarith) k), one_mul]; exact hk1
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [mul_inv_lt_iff₀ (zpow_pos (by linarith) k), mul_comm, ← zpow_add_one₀ (show (4 + Real.sqrt 17) ≠ 0 by positivity)]; exact hk2
    have : w' * epsU1 ^ (-k) = 1 := Units.ext hz
    rw [mul_eq_one_iff_eq_inv, zpow_neg, inv_inv] at this
    rw [this]
  rcases hA0.lt_or_gt with h | h
  · obtain ⟨k, hk⟩ := main (-w) (by
      rw [Units.val_neg, show (((-(w : OF)) : OF) : F) = -((w : OF) : F) from rfl]
      unfold tauPlus at h ⊢; simp; linarith)
    exact ⟨k, Or.inr (by rw [← hk, Units.val_neg, neg_neg])⟩
  · obtain ⟨k, hk⟩ := main w h
    exact ⟨k, Or.inl hk⟩

lemma tp_unit_square (n : OF) (hn : IsUnit n) (htp : totallyPositive (n : F)) :
    ∃ η : OFˣ, n = (η : OF) * (η : OF) := by
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨k, hk | hk⟩ := unit_structure u
  · have hm := htp.2
    rw [hk, (tau_epsU1_zpow k).2] at hm
    have hs := four_lt_sqrt17
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | hodd
    · refine ⟨epsU1 ^ j, ?_⟩
      rw [hk, ← Units.val_mul, ← zpow_add]
    · exfalso
      have : (4 - Real.sqrt 17) ^ k < 0 := Odd.zpow_neg hodd (by linarith)
      linarith
  · exfalso
    have hp := htp.1
    rw [hk, show (((-((epsU1 ^ k : OFˣ) : OF)) : OF) : F) = -((((epsU1 ^ k : OFˣ) : OF)) : F) from rfl] at hp
    have h1 := (tau_epsU1_zpow k).1
    unfold tauPlus at hp h1
    simp at hp
    have : 0 < (4 + Real.sqrt 17) ^ k := zpow_pos (by positivity) k
    linarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma nrd_mul' (x y : D) : nrd (x * y) = nrd x * nrd y := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

lemma smul_OF_D' (a : OF) (x : D) : a • x = (a : F) • x := by
  rw [← algebraMap_smul F a x]

@[simp] lemma coe_ofNat_OF (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : OF) : F) = ofNat(n) :=
  map_ofNat (algebraMap OF F) n

lemma tauP_add (x y : F) : tauPlus (x + y) = tauPlus x + tauPlus y := by unfold tauPlus; simp; ring
lemma tauM_add (x y : F) : tauMinus (x + y) = tauMinus x + tauMinus y := by unfold tauMinus; simp; ring
lemma tauP_ofNat (n : ℕ) [n.AtLeastTwo] : tauPlus (ofNat(n) : F) = ofNat(n) := by unfold tauPlus; simp
lemma tauM_ofNat (n : ℕ) [n.AtLeastTwo] : tauMinus (ofNat(n) : F) = ofNat(n) := by unfold tauMinus; simp
lemma tauP_one : tauPlus (1 : F) = 1 := by unfold tauPlus; simp
lemma tauM_one : tauMinus (1 : F) = 1 := by unfold tauMinus; simp

lemma irr17 : Irrational (Real.sqrt 17) := by
  have := Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
  simpa using this

lemma tauPlus_zero_iff (z : F) (h : tauPlus z = 0) : z = 0 := by
  unfold tauPlus at h
  by_cases him : z.im = 0
  · rw [him] at h; simp at h; ext <;> simp [h, him]
  · exfalso
    have : Real.sqrt 17 = ((-z.re / z.im : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact irr17.ne_rat _ this

lemma tauMinus_zero_iff (z : F) (h : tauMinus z = 0) : z = 0 := by
  unfold tauMinus at h
  by_cases him : z.im = 0
  · rw [him] at h; simp at h; ext <;> simp [h, him]
  · exfalso
    have : Real.sqrt 17 = ((z.re / z.im : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact irr17.ne_rat _ this

lemma norm_one_small (y : D) (h : nrd y = 1) (hns : y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) :
    |tauPlus y.re| < 1 ∧ |tauMinus y.re| < 1 := by
  have hp : tauPlus (nrd y) = 1 := by rw [h, tauP_one]
  have hm : tauMinus (nrd y) = 1 := by rw [h, tauM_one]
  simp only [nrd, pow_two, tauP_add, tauPlus_mul, tauP_ofNat] at hp
  simp only [nrd, pow_two, tauM_add, tauMinus_mul, tauM_ofNat] at hm
  have sqpos : ∀ a : ℝ, a ≠ 0 → 0 < a ^ 2 := fun a ha => lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  have pos : 0 < tauPlus y.imI ^ 2 + 3 * tauPlus y.imJ ^ 2 + 3 * tauPlus y.imK ^ 2 ∧
      0 < tauMinus y.imI ^ 2 + 3 * tauMinus y.imJ ^ 2 + 3 * tauMinus y.imK ^ 2 := by
    have n1 := sq_nonneg (tauPlus y.imI); have n2 := sq_nonneg (tauPlus y.imJ)
    have n3 := sq_nonneg (tauPlus y.imK); have n4 := sq_nonneg (tauMinus y.imI)
    have n5 := sq_nonneg (tauMinus y.imJ); have n6 := sq_nonneg (tauMinus y.imK)
    rcases hns with h1 | h1 | h1
    · have a := sqpos _ (fun h => h1 (tauPlus_zero_iff _ h))
      have b := sqpos _ (fun h => h1 (tauMinus_zero_iff _ h))
      constructor <;> linarith
    · have a := sqpos _ (fun h => h1 (tauPlus_zero_iff _ h))
      have b := sqpos _ (fun h => h1 (tauMinus_zero_iff _ h))
      constructor <;> linarith
    · have a := sqpos _ (fun h => h1 (tauPlus_zero_iff _ h))
      have b := sqpos _ (fun h => h1 (tauMinus_zero_iff _ h))
      constructor <;> linarith
  constructor
  · rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [pos.1]
  · rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [pos.2]

lemma trd_small (t : OF) (h1 : |tauPlus (t : F)| < 2) (h2 : |tauMinus (t : F)| < 2) :
    cv t = 0 ∧ (cu t = -1 ∨ cu t = 0 ∨ cu t = 1) := by
  obtain ⟨tA, tB⟩ := tau_coords t
  have hs := four_lt_sqrt17
  have hdiff : tauPlus (t : F) - tauMinus (t : F) = (cv t : ℝ) * Real.sqrt 17 := by rw [tA, tB]; ring
  have a1 := abs_lt.1 h1; have a2 := abs_lt.1 h2
  have hv : cv t = 0 := by
    by_contra hv
    rcases lt_or_gt_of_ne hv with h | h
    · have : (cv t : ℝ) ≤ -1 := by exact_mod_cast (show cv t ≤ -1 by omega)
      nlinarith
    · have : (1 : ℝ) ≤ cv t := by exact_mod_cast (show 1 ≤ cv t by omega)
      nlinarith
  refine ⟨hv, ?_⟩
  rw [hv] at tA; push_cast at tA
  have : -2 < cu t := by have : (-2 : ℝ) < cu t := by linarith
                         exact_mod_cast this
  have : cu t < 2 := by have : (cu t : ℝ) < 2 := by linarith
                        exact_mod_cast this
  omega



lemma tauP_two_mul (z : F) : tauPlus (2 * z) = 2 * tauPlus z := by rw [tauPlus_mul, tauP_ofNat]
lemma tauM_two_mul (z : F) : tauMinus (2 * z) = 2 * tauMinus z := by rw [tauMinus_mul, tauM_ofNat]

lemma nrd_smul (f : F) (x : D) : nrd (f • x) = f^2 * nrd x := by
  simp only [nrd, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]; ring

lemma tau_nrd_nonneg (x : D) : 0 ≤ tauPlus (nrd x) ∧ 0 ≤ tauMinus (nrd x) := by
  simp only [nrd, pow_two, tauP_add, tauPlus_mul, tauP_ofNat, tauM_add, tauMinus_mul, tauM_ofNat]
  constructor
  · nlinarith [mul_self_nonneg (tauPlus x.re), mul_self_nonneg (tauPlus x.imI), mul_self_nonneg (tauPlus x.imJ),
      mul_self_nonneg (tauPlus x.imK)]
  · nlinarith [mul_self_nonneg (tauMinus x.re), mul_self_nonneg (tauMinus x.imI), mul_self_nonneg (tauMinus x.imJ),
      mul_self_nonneg (tauMinus x.imK)]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero QuadraticAlgebra

noncomputable def cu4 : OF →+* ZMod 4 where
  toFun z := (cu z : ZMod 4)
  map_one' := by simp [cu_one.1]
  map_mul' z w := by
    rw [(cu_mul z w).1]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; ring
  map_zero' := by simp [cu_zero.1]
  map_add' z w := by rw [(cu_add z w).1]; push_cast; ring

noncomputable def cu2 : OF →+* ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp cu4

lemma cu2_apply (z : OF) : cu2 z = (cu z : ZMod 2) := by
  simp [cu2, cu4]

lemma cu_of_coe (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u := (coords_eq z u v h).1

lemma coe_two_OF : ((2 : OF) : F) = 2 := by
  rw [show ((2:OF):F) = algebraMap OF F 2 from rfl, map_ofNat]
lemma coe_alg (x : OF) : algebraMap OF F x = (x : F) := rfl
lemma cu_two : cu (2 : OF) = 2 := cu_of_coe _ 2 0 (by rw [coe_two_OF]; ext <;> simp [re_ofNat, im_ofNat])
lemma cu_omegaO : cu omegaO = 0 := cu_of_coe _ 0 1 (by rw [coe_omegaO]; ext <;> simp)

noncomputable def etaQ : OF := 2 - omegaO

lemma coe_etaQ : ((etaQ : OF) : F) = ⟨3/2, -1/2⟩ := by
  unfold etaQ; push_cast [coe_omegaO, coe_two_OF]; ext <;> norm_num [re_ofNat, im_ofNat]

lemma cu_etaQ : cu etaQ = 2 := cu_of_coe _ 2 (-1) (by rw [coe_etaQ]; ext <;> norm_num)

lemma two_mem_Q : (2 : OF) ∈ Q := Ideal.subset_span (Or.inl (by rw [coe_alg, coe_two_OF]))
lemma omegaO_mem_Q : omegaO ∈ Q := Ideal.subset_span (Or.inr (by rw [coe_alg, coe_omegaO, omega_eq']))

lemma mem_Q_iff (z : OF) : z ∈ Q ↔ cu2 z = 0 := by
  constructor
  · intro hz
    have hle : Q ≤ RingHom.ker cu2 := by
      unfold Q; rw [Ideal.span_le]
      rintro x (hx | hx) <;> simp only [SetLike.mem_coe, RingHom.mem_ker, cu2_apply]
      · rw [cu_of_coe x 2 0 (by rw [← coe_alg, hx]; ext <;> simp [re_ofNat, im_ofNat])]; rfl
      · rw [cu_of_coe x 0 1 (by rw [← coe_alg, hx, omega_eq']; ext <;> simp)]; rfl
    exact hle hz
  · intro hz
    rw [cu2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨k, hk⟩ := hz
    rw [OF_eq_lin z, hk]; push_cast
    exact Q.add_mem (Q.mul_mem_right _ two_mem_Q) (Q.mul_mem_left _ omegaO_mem_Q)

lemma Q_eq_span : Q = Ideal.span {etaQ} := by
  apply le_antisymm
  · unfold Q; rw [Ideal.span_le]
    rintro x (hx | hx) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    · refine ⟨-(1 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        map_mul, map_neg, map_add, map_one, coe_alg, coe_alg, coe_etaQ, coe_omegaO]
      ext <;> norm_num [re_ofNat, im_ofNat]
    · refine ⟨-(2 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        omega_eq', map_mul, map_neg, map_add, coe_alg, coe_alg, coe_alg, coe_etaQ, coe_omegaO, coe_two_OF]
      ext <;> norm_num [re_ofNat, im_ofNat]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_Q_iff, cu2_apply, cu_etaQ]; rfl

lemma two_not_mem_Q2 : (2 : OF) ∉ Q ^ 2 := by
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have h := congrArg cu4 ha
  rw [map_mul, map_pow] at h
  have e1 : cu4 etaQ = 2 := by simp [cu4, cu_etaQ]
  have e2 : cu4 2 = 2 := by simp [cu4, cu_two]
  rw [e1, e2] at h
  revert h; generalize cu4 a = A; revert A; decide

/-- Discreteness of `ℤᵐ⁰`. -/
lemma le_exp_neg_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  have hne : (exp (-1 : ℤ) : ℤᵐ⁰) ≠ 0 := exp_ne_zero
  rw [← lt_mul_exp_iff_le hne, ← exp_add]; simpa using h

section
variable (R : Place)

lemma v_coe (k : F) : Valued.v (algebraMap F (LocalField R) k) = R.valuation F k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R k

lemma v_two : Valued.v (2 : LocalField R) = R.intValuation (2 : OF) := by
  rw [show (2 : LocalField R) = algebraMap F (LocalField R) (algebraMap OF F 2) by
    rw [map_ofNat, map_ofNat], v_coe,
    HeightOneSpectrum.valuation_of_algebraMap]

lemma intVal_eq_exp (z : OF) (hz : z ≠ 0) : ∃ n : ℕ, R.intValuation z = exp (-(n : ℤ)) := by
  have h0 := R.intValuation_ne_zero z hz
  have h1 := R.intValuation_le_one z
  have hl : log (R.intValuation z) ≤ 0 := by
    rw [log_le_iff_le_exp h0]; simpa using h1
  refine ⟨(-(log (R.intValuation z))).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log h0]

variable {R}

lemma descend (hR : R.asIdeal = Q) (z : OF) (n : ℕ) (hz : R.intValuation z = exp (-(n : ℤ))) :
    ∃ z', z = etaQ ^ n * z' ∧ z' ∉ Q := by
  have hmem : z ∈ Q ^ n := by
    rw [← hR]; exact (R.intValuation_le_pow_iff_mem z n).1 (le_of_eq hz)
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨z', hz'⟩ := hmem
  refine ⟨z', by rw [← hz', mul_comm], fun hq => ?_⟩
  have : z ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, pow_succ, ← hz', mul_comm z']
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hq
  have h2 := (R.intValuation_le_pow_iff_mem z (n + 1)).2 this
  rw [hz, exp_le_exp] at h2; push_cast at h2; omega

lemma res_F (hR : R.asIdeal = Q) (k : F) (hk : R.valuation F k = 1) : R.valuation F (k - 1) < 1 := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := OF) k
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF : algebraMap OF F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective OF F)).2 hy0
  have hyv := R.intValuation_ne_zero y hy0
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_eq_one_iff_eq hyv] at hk
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hk; exact hyv hk.symm
  obtain ⟨n, hn⟩ := intVal_eq_exp R y hy0
  obtain ⟨x', rfl, hx'⟩ := descend hR x n (hk.trans hn)
  obtain ⟨y', rfl, hy'⟩ := descend hR y n hn
  have hdiff : x' - y' ∈ Q := by
    rw [mem_Q_iff] at hx' hy' ⊢
    rw [map_sub]
    revert hx' hy'; generalize cu2 x' = A; generalize cu2 y' = B; revert A B; decide
  have hmem : etaQ ^ n * x' - etaQ ^ n * y' ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hdiff
  have hle := (R.intValuation_le_pow_iff_mem _ (n + 1)).2 hmem
  rw [show algebraMap OF F (etaQ ^ n * x') / algebraMap OF F (etaQ ^ n * y') - 1 =
      algebraMap OF F (etaQ ^ n * x' - etaQ ^ n * y') / algebraMap OF F (etaQ ^ n * y') by
    rw [map_sub]; field_simp]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_lt_one₀ (zero_lt_iff.2 hyv), hn]
  exact lt_of_le_of_lt hle (by rw [exp_lt_exp]; push_cast; omega)

lemma res_C (hR : R.asIdeal = Q) (a : LocalField R) (ha : Valued.v a = 1) :
    Valued.v (a - 1) < 1 := by
  set S : Set (LocalField R) := {y | Valued.v (y - a) < 1}
  have hopen : IsOpen S := by
    have h1 : IsOpen {x : LocalField R | Valued.v x < 1} := by
      have := @Valued.isOpen_ball (LocalField R) _ ℤᵐ⁰ _ _ 1
      convert this using 2
      funext x; exact propext (Valuation.restrict_lt_one_iff (Valued.v : Valuation (LocalField R) ℤᵐ⁰)).symm
    exact h1.preimage (continuous_id.sub continuous_const)
  have hne : S.Nonempty := ⟨a, by simp [S]⟩
  obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := F) (v := R)).exists_mem_open hopen hne
  have hk1 : Valued.v (algebraMap F (LocalField R) k) = 1 := by
    rw [← ha]; exact Valuation.map_eq_of_sub_lt _ (by rw [ha]; exact hk)
  rw [v_coe] at hk1
  have h2 := res_F hR k hk1
  rw [← v_coe, map_sub, map_one] at h2
  have : a - 1 = (a - algebraMap F (LocalField R) k) + (algebraMap F (LocalField R) k - 1) := by ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ h2
  rw [Valuation.map_sub_swap]; exact hk
end

lemma v2_facts (R : Place) (hR : R.asIdeal = Q) :
    Valued.v (2 : LocalField R) ≤ exp (-1) ∧ ¬ Valued.v (2 : LocalField R) ≤ exp (-2) := by
  rw [v_two]
  constructor
  · have := (R.intValuation_le_pow_iff_mem (2 : OF) 1).2 (by rw [hR, pow_one]; exact two_mem_Q)
    simpa using this
  · intro h
    have := (R.intValuation_le_pow_iff_mem (2 : OF) 2).1 (by simpa using h)
    rw [hR] at this; exact two_not_mem_Q2 this

lemma sq_lt_one' {x : ℤᵐ⁰} (h : x < 1) : x * x < 1 :=
  calc x * x ≤ x * 1 := mul_le_mul' le_rfl h.le
    _ = x := mul_one x
    _ < 1 := h
lemma mul_le_self' {x y : ℤᵐ⁰} (h : y ≤ 1) : x * y ≤ x :=
  calc x * y ≤ x * 1 := mul_le_mul' le_rfl h
    _ = x := mul_one x

lemma unit_case1 (R : Place) (hR : R.asIdeal = Q) (x s : LocalField R) (hx : Valued.v x = 1)
    (hs : Valued.v s < 1) (h : x * (1 - x) = 1 + s) : False := by
  have hu := res_C hR x hx
  set u := x - 1
  have e : 1 + (u + u * u) = -s := by simp only [u]; linear_combination -h
  have h1 : Valued.v (1 + (u + u * u)) = 1 :=
    Valuation.map_one_add_of_lt _ (Valuation.map_add_lt _ hu (by rw [map_mul]; exact sq_lt_one' hu))
  rw [e, Valuation.map_neg] at h1
  exact (lt_irrefl (1 : ℤᵐ⁰)) (h1 ▸ hs)

theorem dyadic_obstruction (R : Place) (hR : R.asIdeal = Q) (m : ℕ) (hm : 2 ≤ m)
    (M : Matrix (Fin 2) (Fin 2) (LocalField R)) (hM : M ∈ localStandard R m)
    (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (htr : M 0 0 + M 1 1 = (t : LocalField R)) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : False := by
  obtain ⟨hent, c, hc⟩ := hM
  obtain ⟨h2le, h2not⟩ := v2_facts R hR
  have hv2 : Valued.v (2 : LocalField R) < 1 :=
    lt_of_le_of_lt h2le (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have hvle : ∀ i j, Valued.v (M i j) ≤ 1 := fun i j => hent i j
  set a := M 0 0
  set d := M 1 1
  set s' : LocalField R := M 0 1 * 2 ^ (m - 2) * (c : LocalField R)
  have hs'1 : Valued.v s' ≤ 1 := by
    simp only [s', map_mul, map_pow]
    exact mul_le_one' (mul_le_one' (hvle 0 1) (pow_le_one' hv2.le _)) c.2
  have hdet' : a * d = 1 + 4 * s' := by
    have h4 : (2 : LocalField R) ^ m = 4 * 2 ^ (m - 2) := by
      rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num [mul_comm]
    rw [hc, h4] at hdet; simp only [s']; linear_combination hdet
  have hv4 : Valued.v (4 * s') < 1 := by
    rw [map_mul, show (4 : LocalField R) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_self' hs'1) (sq_lt_one' hv2)
  have hva : Valued.v a = 1 := by
    have h1 : Valued.v a * Valued.v d = 1 := by
      rw [← map_mul, hdet']; exact Valuation.map_one_add_of_lt _ hv4
    apply le_antisymm (hvle 0 0)
    rw [← h1]; exact mul_le_self' (hvle 1 1)
  rcases ht with rfl | rfl | rfl
  · -- t = -1
    apply unit_case1 R hR (-a) (4 * s') (by rw [Valuation.map_neg]; exact hva) hv4
    have : d = -1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]; ring
  · -- t = 0
    have hd : d = -a := by push_cast at htr; linear_combination htr
    have hu := res_C hR a hva
    set u := a - 1
    have e : u * u = 2 * (-(1 + (u + 2 * s'))) := by
      simp only [u]; rw [hd] at hdet'; linear_combination -hdet'
    have hw : Valued.v (-(1 + (u + 2 * s'))) = 1 := by
      rw [Valuation.map_neg]
      apply Valuation.map_one_add_of_lt
      apply Valuation.map_add_lt _ hu
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_self' hs'1) hv2
    have h3 : Valued.v u * Valued.v u = Valued.v (2 : LocalField R) := by
      rw [← map_mul, e, map_mul, hw, mul_one]
    apply h2not
    rw [← h3]
    have hu1 := le_exp_neg_one hu
    calc Valued.v u * Valued.v u ≤ exp (-1) * exp (-1) := mul_le_mul' hu1 hu1
      _ = exp (-2) := by rw [← exp_add]; norm_num
  · -- t = 1
    apply unit_case1 R hR a (4 * s') hva hv4
    have : d = 1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma nrd_eq_zero' {y : D} (h : nrd y = 0) : y = 0 := by
  have h1 := congrArg QuadraticAlgebra.re h
  simp [nrd, pow_two] at h1
  have s1 := mul_self_nonneg y.re.re
  have s2 := mul_self_nonneg y.re.im
  have s3 := mul_self_nonneg y.imI.re
  have s4 := mul_self_nonneg y.imI.im
  have s5 := mul_self_nonneg y.imJ.re
  have s6 := mul_self_nonneg y.imJ.im
  have s7 := mul_self_nonneg y.imK.re
  have s8 := mul_self_nonneg y.imK.im
  have a1 : y.re.re = 0 := by nlinarith
  have a2 : y.re.im = 0 := by nlinarith
  have a3 : y.imI.re = 0 := by nlinarith
  have a4 : y.imI.im = 0 := by nlinarith
  have a5 : y.imJ.re = 0 := by nlinarith
  have a6 : y.imJ.im = 0 := by nlinarith
  have a7 : y.imK.re = 0 := by nlinarith
  have a8 : y.imK.im = 0 := by nlinarith
  ext <;> simp [a1, a2, a3, a4, a5, a6, a7, a8]

lemma nrd_mul'' (x y : D) : nrd (x * y) = nrd x * nrd y := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

instance D_noZeroDivisors : NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have := congrArg nrd h
    rw [nrd_mul''] at this
    have h0 : nrd (0 : D) = 0 := by simp [nrd]
    rw [h0] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (nrd_eq_zero' h)
    · exact Or.inr (nrd_eq_zero' h)

instance D_isDomain : IsDomain D := NoZeroDivisors.to_isDomain D

/-- Every element of `D` satisfies its reduced characteristic polynomial. -/
lemma quat_rel (x : D) : x * x - (trd x) • x + (nrd x) • (1 : D) = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [trd, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, pow_two] <;> ring

lemma isIntegral_of_smul_mem_D (N : Submodule ℤ D) (hN : N ≠ ⊥) (hN' : N.FG) (x : D)
    (hx : ∀ n ∈ N, x * n ∈ N) : IsIntegral ℤ x := by
  let A' : Subalgebra ℤ D :=
    { carrier := { x | ∀ n ∈ N, x * n ∈ N }
      mul_mem' := fun {a b} ha hb n hn => by rw [mul_assoc]; exact ha _ (hb _ hn)
      one_mem' := fun n hn => by rw [one_mul]; exact hn
      add_mem' := fun {a b} ha hb n hn => by rw [add_mul]; exact N.add_mem (ha _ hn) (hb _ hn)
      zero_mem' := fun n _hn => by rw [zero_mul]; exact N.zero_mem
      algebraMap_mem' := fun r n hn => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact N.smul_mem r hn }
  let f : A' →ₐ[ℤ] Module.End ℤ N :=
    AlgHom.ofLinearMap
      { toFun := fun x => ((LinearMap.mulLeft ℤ (x : D)).restrict (p := N) (q := N) x.prop)
        map_add' := by intro x y; refine LinearMap.ext fun n => Subtype.ext ?_; exact add_mul _ _ _
        map_smul' := by intro r s; refine LinearMap.ext fun n => Subtype.ext ?_; exact smul_mul_assoc _ _ _ }
      (by refine LinearMap.ext fun n => Subtype.ext ?_; exact one_mul _)
      (by intro x y; refine LinearMap.ext fun n => Subtype.ext ?_; exact mul_assoc _ _ _)
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a ∈ N, a ≠ (0 : D) := by
    by_contra! h'
    apply hN
    rwa [eq_bot_iff]
  have : Function.Injective f := by
    change Function.Injective f.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro s hs
    have : (s : D) * a = 0 := congr_arg Subtype.val (LinearMap.congr_fun hs ⟨a, ha₁⟩)
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right ha₂)
  change IsIntegral ℤ (A'.val ⟨x, hx⟩)
  rw [isIntegral_algHom_iff A'.val Subtype.val_injective, ← isIntegral_algHom_iff f this]
  have : Module.Finite ℤ N := by rwa [Module.Finite.iff_fg]
  apply Algebra.IsIntegral.isIntegral

lemma isIntegral_of_stable (L : Submodule OF D) (hfg : L.FG) (hne : L ≠ ⊥) (x : D)
    (hx : ∀ y ∈ L, x * y ∈ L) : IsIntegral ℤ x := by
  have hfg' : (L.restrictScalars ℤ).FG := hfg.restrictScalars
  have hne' : L.restrictScalars ℤ ≠ ⊥ := by
    intro h; apply hne; rw [eq_bot_iff]; intro y hy
    have : y ∈ L.restrictScalars ℤ := hy
    rw [h] at this; exact this
  exact isIntegral_of_smul_mem_D (L.restrictScalars ℤ) hne' hfg' x (fun y hy => hx y hy)

lemma mem_OF_of_isIntegral (c : F) (h : IsIntegral ℤ c) : ∃ w : OF, (w : F) = c :=
  ⟨⟨c, h⟩, rfl⟩


lemma algebraMap_FD_inj : Function.Injective (algebraMap F D) := by
  intro a b h; have := congrArg QuaternionAlgebra.re h; simpa using this

lemma trd_nrd_integral (x : D) (hx : IsIntegral ℤ x) :
    (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x) := by
  by_cases hsc : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · obtain ⟨hI, hJ, hK⟩ := hsc
    have hxs : x = algebraMap F D x.re := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [hI, hJ, hK]
    have hre : IsIntegral ℤ x.re := by
      rw [hxs] at hx
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F D) algebraMap_FD_inj).1 hx
    obtain ⟨w, hw⟩ := mem_OF_of_isIntegral _ hre
    refine ⟨⟨2 * w, ?_⟩, ⟨w * w, ?_⟩⟩
    · rw [show ((2 * w : OF) : F) = 2 * (w : F) from by
        rw [show ((2 * w : OF) : F) = algebraMap OF F (2 * w) from rfl, map_mul, map_ofNat], hw]; rfl
    · rw [show ((w * w : OF) : F) = (w : F) * (w : F) by push_cast; ring, hw]; simp [nrd, hI, hJ, hK, pow_two]
  · obtain ⟨f, hfm, hf0⟩ := hx
    set g : F[X] := X ^ 2 - C (trd x) * X + C (nrd x) with hg
    have hgm : g.Monic := by
      rw [hg]; monicity!
    have hgx : aeval x g = 0 := by
      rw [hg]; simp only [map_add, map_sub, map_mul, aeval_X_pow, aeval_C, aeval_X]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, pow_two]
      exact quat_rel x
    have hfx : aeval x (f.map (algebraMap ℤ F)) = 0 := by
      rw [aeval_map_algebraMap]; exact hf0
    set r := (f.map (algebraMap ℤ F)) %ₘ g with hr
    have hrx : aeval x r = 0 := by
      have e := modByMonic_add_div (f.map (algebraMap ℤ F)) g
      have := congrArg (aeval x) e
      rw [map_add, map_mul, hgx, zero_mul, add_zero, hfx] at this
      exact this
    have hrdeg : r.degree ≤ 1 := by
      have hgd : g.degree = 2 := by rw [hg]; compute_degree!
      have : r.degree < 2 := by rw [← hgd, hr]; exact degree_modByMonic_lt _ hgm
      exact Order.le_of_lt_succ this
    have hrlin := eq_X_add_C_of_degree_le_one hrdeg
    have hcoef : r.coeff 1 = 0 ∧ r.coeff 0 = 0 := by
      rw [hrlin] at hrx
      simp only [map_add, map_mul, aeval_C, aeval_X] at hrx
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hrx
      have hI := congrArg QuaternionAlgebra.imI hrx
      have hJ := congrArg QuaternionAlgebra.imJ hrx
      have hK := congrArg QuaternionAlgebra.imK hrx
      have hR := congrArg QuaternionAlgebra.re hrx
      simp at hI hJ hK hR
      have h1 : r.coeff 1 = 0 := by
        by_contra h1
        apply hsc
        exact ⟨hI.resolve_left h1, hJ.resolve_left h1, hK.resolve_left h1⟩
      refine ⟨h1, ?_⟩
      rw [h1] at hR; simpa using hR
    have hr0 : r = 0 := by rw [hrlin, hcoef.1, hcoef.2]; simp
    have hdvd : g ∣ f.map (algebraMap ℤ F) := (modByMonic_eq_zero_iff_dvd hgm).1 hr0
    obtain ⟨G, hG⟩ := integralClosure.mem_lifts_of_monic_of_dvd_map F hfm hgm hdvd
    have c1 := congrArg (fun P => Polynomial.coeff P 1) hG
    have c0 := congrArg (fun P => Polynomial.coeff P 0) hG
    simp only [coeff_map, hg] at c1 c0
    simp at c1 c0
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw⟩ := mem_OF_of_isIntegral (-(algebraMap (integralClosure ℤ F) F (G.coeff 1)))
        (IsIntegral.neg (G.coeff 1).2)
      refine ⟨w, ?_⟩; rw [hw]
      have : algebraMap (integralClosure ℤ F) F (G.coeff 1) = -trd x := c1
      rw [this, neg_neg]
    · obtain ⟨w, hw⟩ := mem_OF_of_isIntegral (algebraMap (integralClosure ℤ F) F (G.coeff 0)) (G.coeff 0).2
      refine ⟨w, ?_⟩; rw [hw]; exact c0

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra IsDedekindDomain

section localize
variable (R : Place)

lemma localize_mul (x y : D) : localize R (x * y) = localize R x * localize R y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [localize, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, map_add, map_mul, map_sub, map_neg, map_ofNat]

lemma localize_add (x y : D) : localize R (x + y) = localize R x + localize R y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma localize_sub (x y : D) : localize R (x - y) = localize R x - localize R y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma localize_alg (c : F) : localize R (algebraMap F D c) =
    algebraMap (LocalField R) (LocalD R) (algebraMap F (LocalField R) c) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma localize_one : localize R (1 : D) = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma localize_imI (x : D) : (localize R x).imI = algebraMap F (LocalField R) x.imI := rfl
lemma localize_imJ (x : D) : (localize R x).imJ = algebraMap F (LocalField R) x.imJ := rfl
lemma localize_imK (x : D) : (localize R x).imK = algebraMap F (LocalField R) x.imK := rfl

lemma continuous_mulLeft_local (X : LocalD R) : Continuous (fun Z : LocalD R => X * Z) := by
  apply continuous_induced_rng.2
  have hc : ∀ i : Fin 4, Continuous (fun Z : LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)) Z i) :=
    fun i => (continuous_apply i).comp continuous_induced_dom
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [QuaternionAlgebra.equivTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    apply_rules [Continuous.add, Continuous.sub, Continuous.neg, Continuous.mul, continuous_const]


lemma mem_completed_of_mem {A : Set D} {x : D} (hx : x ∈ A) : localize R x ∈ completed A R :=
  subset_closure ⟨x, hx, rfl⟩

lemma leftmul_completed (I : Set D) (y : D) (hy : ∀ z ∈ I, y * z ∈ I) :
    ∀ Z ∈ completed I R, localize R y * Z ∈ completed I R := by
  intro Z hZ
  have hc := continuous_mulLeft_local R (localize R y)
  have hsub : (fun Z => localize R y * Z) '' completed I R ⊆ completed I R := by
    unfold completed
    calc _ ⊆ closure ((fun Z => localize R y * Z) '' (localize R '' I)) :=
          image_closure_subset_closure_image hc
      _ ⊆ closure (localize R '' I) := closure_mono (by
          rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨y * z, hy z hz, localize_mul R y z⟩)
  exact hsub ⟨Z, hZ, rfl⟩

lemma local_quad (y : D) : localize R y * localize R y -
    algebraMap (LocalField R) (LocalD R) (algebraMap F (LocalField R) (trd y)) * localize R y +
    algebraMap (LocalField R) (LocalD R) (algebraMap F (LocalField R) (nrd y)) = 0 := by
  have h := quat_rel y
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
  have := congrArg (localize R) h
  rw [localize_add, localize_sub, localize_mul, localize_mul, localize_alg, localize_alg] at this
  rw [this]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

end localize

lemma mat_quad {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (t n : K)
    (h : M * M - t • M + n • (1 : Matrix (Fin 2) (Fin 2) K) = 0)
    (hns : ¬ ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    M 0 0 + M 1 1 = t ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = n := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have htr : M 0 0 + M 1 1 = t := by
    by_contra hne
    have hne' : M 0 0 + M 1 1 - t ≠ 0 := sub_ne_zero.2 hne
    have a01 : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1 - t) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right hne'
    have a10 : M 1 0 = 0 := by
      have : M 1 0 * (M 0 0 + M 1 1 - t) = 0 := by linear_combination e10
      exact (mul_eq_zero.1 this).resolve_right hne'
    have a11 : M 0 0 = M 1 1 := by
      have : (M 0 0 - M 1 1) * (M 0 0 + M 1 1 - t) = 0 := by linear_combination e00 - e11
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne')
    apply hns; refine ⟨M 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [a01, a10, a11]
  refine ⟨htr, ?_⟩
  have : M 1 1 = t - M 0 0 := by linear_combination htr
  rw [this]; linear_combination -e00

lemma local_obs (R : Place) (hR : R.asIdeal = Q) (m : ℕ) (hm : 2 ≤ m)
    (e : LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R)) (y : D) (hy1 : nrd y = 1)
    (hns : y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (htr : trd y = t) (x0 : (LocalD R)ˣ)
    (hmem : e (((x0⁻¹ : (LocalD R)ˣ) : LocalD R) * localize R y * x0) ∈ localStandard R m) : False := by
  set X := localize R y
  set a := ((x0⁻¹ : (LocalD R)ˣ) : LocalD R) * X * x0 with ha
  set K := LocalField R
  clear_value a
  have hq := local_quad R y
  rw [htr, hy1, map_intCast, map_one, map_one] at hq
  have hqa : a * a - algebraMap K (LocalD R) (t : K) * a + 1 = 0 := by
    have : a * a - algebraMap K (LocalD R) (t : K) * a + 1 =
        ((x0⁻¹ : (LocalD R)ˣ) : LocalD R) * (X * X - algebraMap K (LocalD R) (t : K) * X + 1) * x0 := by
      simp only [ha, mul_add, mul_sub, add_mul, sub_mul, mul_assoc, Units.mul_inv_cancel_left]
      rw [Algebra.left_comm, one_mul, Units.inv_mul]
    rw [this, hq, mul_zero, zero_mul]
  set M := e a
  have hM : M * M - (t : K) • M + (1 : K) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have := congrArg e hqa
    rw [map_add, map_sub, map_mul, map_mul, AlgEquiv.commutes, map_one, map_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at this
    rw [one_smul]; exact this
  have hnsM : ¬ ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩
    have hac : a = algebraMap K (LocalD R) c := by
      apply e.injective; rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]; exact hc
    have hX : X = algebraMap K (LocalD R) c := by
      have : X = (x0 : LocalD R) * a * ((x0⁻¹ : (LocalD R)ˣ) : LocalD R) := by
        simp [ha, mul_assoc]
      rw [this, hac, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
    have hinj := (algebraMap F K).injective
    rcases hns with h | h | h
    · apply h
      have := congrArg QuaternionAlgebra.imI hX
      rw [show X.imI = algebraMap F K y.imI from rfl,
        show (algebraMap K (LocalD R) c).imI = 0 by simp [Algebra.algebraMap_eq_smul_one]] at this
      exact (map_eq_zero _).1 this
    · apply h
      have := congrArg QuaternionAlgebra.imJ hX
      rw [show X.imJ = algebraMap F K y.imJ from rfl,
        show (algebraMap K (LocalD R) c).imJ = 0 by simp [Algebra.algebraMap_eq_smul_one]] at this
      exact (map_eq_zero _).1 this
    · apply h
      have := congrArg QuaternionAlgebra.imK hX
      rw [show X.imK = algebraMap F K y.imK from rfl,
        show (algebraMap K (LocalD R) c).imK = 0 by simp [Algebra.algebraMap_eq_smul_one]] at this
      exact (map_eq_zero _).1 this
  obtain ⟨h1, h2⟩ := mat_quad M (t : K) 1 hM hnsM
  exact dyadic_obstruction R hR m hm M hmem t ht h1 h2


lemma scalar_of_criterion (A : Set D)
    (hint : ∀ x ∈ A, (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x))
    (hobs : ∀ y ∈ A, nrd y = 1 → (y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) →
      ∀ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) → trd y = t → False)
    (y : D) (hy : y ∈ A) (hn : nrd y = 1) : y.imI = 0 ∧ y.imJ = 0 ∧ y.imK = 0 := by
  by_contra hns
  have hns' : y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0 := by tauto
  obtain ⟨⟨t, ht⟩, -⟩ := hint y hy
  obtain ⟨s1, s2⟩ := norm_one_small y hn hns'
  have h1 : |tauPlus (t : F)| < 2 := by
    rw [ht, trd, tauP_two_mul, abs_mul]; norm_num; linarith
  have h2 : |tauMinus (t : F)| < 2 := by
    rw [ht, trd, tauM_two_mul, abs_mul]; norm_num; linarith
  obtain ⟨hv, hu⟩ := trd_small t h1 h2
  have htF : (t : F) = ((cu t : ℤ) : F) := by
    rw [c_spec t, hv]; ext <;> simp
  exact hobs y hy hn hns' (cu t) hu (by rw [← ht, htF])

theorem scalar_units_criterion (A : Set D)
    (hint : ∀ x ∈ A, (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x))
    (hsmul : ∀ (a : OF) (x : D), x ∈ A → (a : F) • x ∈ A) (hone : (1 : D) ∈ A)
    (hobs : ∀ y ∈ A, nrd y = 1 → (y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) →
      ∀ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) → trd y = t → False) :
    onlyScalarUnits A := by
  have scalar_mem : ∀ a : OF, scalar (a : F) ∈ A := fun a => by
    rw [show scalar (a : F) = (a : F) • (1 : D) from Algebra.algebraMap_eq_smul_one _]
    exact hsmul a 1 hone
  intro x
  constructor
  · rintro ⟨hx, hxi⟩
    have hmul : nrd (x : D) * nrd ((x⁻¹ : Dˣ) : D) = 1 := by
      rw [← nrd_mul', Units.mul_inv]; simp [nrd]
    obtain ⟨-, ⟨n, hn⟩⟩ := hint _ hx
    obtain ⟨-, ⟨n', hn'⟩⟩ := hint _ hxi
    have hnn : n * n' = 1 := by
      apply NumberField.RingOfIntegers.ext; rw [coe_mulOF, hn, hn', hmul]; rfl
    have hnu : IsUnit n := isUnit_of_mul_one n n' hnn
    have htp : totallyPositive (n : F) := by
      have h1 := tau_nrd_nonneg (x : D)
      have e1 : tauPlus (nrd (x : D)) * tauPlus (nrd ((x⁻¹ : Dˣ) : D)) = 1 := by
        rw [← tauPlus_mul, hmul, tauP_one]
      have e2 : tauMinus (nrd (x : D)) * tauMinus (nrd ((x⁻¹ : Dˣ) : D)) = 1 := by
        rw [← tauMinus_mul, hmul, tauM_one]
      rw [hn]
      constructor
      · rcases h1.1.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at e1; norm_num at e1
      · rcases h1.2.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at e2; norm_num at e2
    obtain ⟨η, hη⟩ := tp_unit_square n hnu htp
    set f : F := (((η⁻¹ : OFˣ) : OF) : F)
    set y : D := f • (x : D)
    have hy : y ∈ A := hsmul _ _ hx
    have hηf : f * ((η : OF) : F) = 1 := by
      simp only [f]; rw [← coe_mulOF, Units.inv_mul]; rfl
    have hyn : nrd y = 1 := by
      rw [nrd_smul, ← hn, hη, coe_mulOF]
      linear_combination (1 + f * (η : F)) * hηf
    obtain ⟨hI, hJ, hK⟩ := scalar_of_criterion A hint hobs y hy hyn
    have hre : y.re ^ 2 = 1 := by
      have := hyn; simp only [nrd, hI, hJ, hK] at this; linear_combination this
    have hre' : y.re = 1 ∨ y.re = -1 := by
      have : (y.re - 1) * (y.re + 1) = 0 := by linear_combination hre
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hyscal : y = scalar y.re := by
      ext <;> simp [scalar, hI, hJ, hK]
    have hxy : (x : D) = ((η : OF) : F) • y := by
      simp only [y, smul_smul]
      rw [mul_comm, hηf, one_smul]
    rcases hre' with h | h
    · refine ⟨η, ?_⟩
      rw [hxy, hyscal, h]; simp [scalar, Algebra.algebraMap_eq_smul_one]
    · refine ⟨-η, ?_⟩
      rw [hxy, hyscal, h]; simp [scalar, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨a, ha⟩
    refine ⟨?_, ?_⟩
    · rw [ha]; exact scalar_mem (a : OF)
    · have hinv : ((x⁻¹ : Dˣ) : D) = scalar (((a⁻¹ : OFˣ) : OF) : F) := by
        apply Units.inv_eq_of_mul_eq_one_right
        rw [ha]; simp only [scalar, ← map_mul]
        rw [Units.mul_inv, map_one, map_one]
      rw [hinv]; exact scalar_mem _

lemma Q_isPrime : Q.IsPrime := by
  have : Q = RingHom.ker cu2 := by ext z; rw [mem_Q_iff, RingHom.mem_ker]
  rw [this]; exact RingHom.ker_isPrime cu2

lemma Q_ne_bot : Q ≠ ⊥ := by
  intro h; have := two_mem_Q; rw [h, Ideal.mem_bot] at this
  have h2 := congrArg (fun z : OF => (z : F)) this
  simp [coe_two_OF] at h2

noncomputable def placeQ : Place := ⟨Q, Q_isPrime, Q_ne_bot⟩

lemma lattice_ne_bot (L : Submodule OF D) (hspan : Submodule.span F (L : Set D) = ⊤) : L ≠ ⊥ := by
  intro h; rw [h] at hspan; simp at hspan

lemma lattice_ne_bot' (L : Submodule OF D) (h1 : (1 : D) ∈ L) : L ≠ ⊥ := by
  intro h; rw [h, Submodule.mem_bot] at h1; exact one_ne_zero h1

theorem eichler_units (A : Set D) (m : ℕ) (hm : 2 ≤ m) (hA : eichlerLevel A m) :
    onlyScalarUnits A ∧ ∀ I, locallyPrincipal A I → onlyScalarUnits (leftOrder I) := by
  obtain ⟨⟨⟨L, hL, hfg, -⟩, hone, hmul⟩, -, hQ, -⟩ := hA
  obtain ⟨e, he⟩ := hQ placeQ rfl
  have hone_c : (1 : LocalD placeQ) ∈ completed A placeQ := by
    rw [← localize_one]; exact mem_completed_of_mem placeQ hone
  refine ⟨?_, ?_⟩
  · apply scalar_units_criterion
    · intro x hx
      apply trd_nrd_integral
      apply isIntegral_of_stable L hfg (lattice_ne_bot' L (by rw [← SetLike.mem_coe, hL]; exact hone))
      intro y hy
      rw [← SetLike.mem_coe, hL] at hy ⊢; exact hmul x hx y hy
    · intro a x hx
      rw [← hL] at hx ⊢; rw [← smul_OF_D']; exact Submodule.smul_mem _ _ hx
    · exact hone
    · intro y hy hy1 hns t ht htr
      apply local_obs placeQ rfl m hm e y hy1 hns t ht htr 1
      rw [← he]; refine ⟨localize placeQ y, mem_completed_of_mem placeQ hy, ?_⟩
      simp
  · rintro I ⟨⟨⟨L', hL', hfg', hspan'⟩, -⟩, hloc⟩
    obtain ⟨x0, hx0⟩ := hloc placeQ
    have hx0I : (x0 : LocalD placeQ) ∈ completed I placeQ := by
      rw [hx0]; exact ⟨1, hone_c, mul_one _⟩
    apply scalar_units_criterion
    · intro x hx
      apply trd_nrd_integral
      apply isIntegral_of_stable L' hfg' (lattice_ne_bot L' (by rw [hL']; exact hspan'))
      intro y hy
      rw [← SetLike.mem_coe, hL'] at hy ⊢; exact hx y hy
    · intro a x hx y hy
      rw [smul_mul_assoc, ← smul_OF_D', ← hL']
      have hxy : x * y ∈ L' := by rw [← SetLike.mem_coe, hL']; exact hx y hy
      exact Submodule.smul_mem _ _ hxy
    · intro y hy; rw [one_mul]; exact hy
    · intro y hy hy1 hns t ht htr
      have hX := leftmul_completed placeQ I y hy _ hx0I
      rw [hx0] at hX
      obtain ⟨a, ha, hax⟩ := hX
      apply local_obs placeQ rfl m hm e y hy1 hns t ht htr x0
      rw [← he]; refine ⟨a, ha, ?_⟩
      congr 1
      rw [mul_assoc, ← hax]; simp

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution (A : Set D) (m : ℕ) (hm : 2 ≤ m) (hA : eichlerLevel A m) :
    onlyScalarUnits A ∧ ∀ I, locallyPrincipal A I → onlyScalarUnits (leftOrder I) :=
  eichler_units A m hm hA
