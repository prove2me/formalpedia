-- Prove2me | solution 1 for MagneticBrouwerK43.thm4_splus_linear_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:20:12.840109+00:00
-- url     : https://prove2.me/submissions/add02daf-ac24-4439-a03c-358485ea9adb

theorem solution (s W : Int) (hge : s ≤ 2 * W) :
    let x := s - W
    (2 * (s - 1) * W - s * (s - 1) = W * W - x * x - (W - x)) ∧
    (2 * (s - 1) * W - s * (s - 1) ≤ W * W - x * x) := by
  intro x
  have hid : 2 * (s - 1) * W - s * (s - 1) = W * W - x * x - (W - x) := by
    change 2 * (s - 1) * W - s * (s - 1) = W * W - (s - W) * (s - W) - (W - (s - W))
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have : W * s = s * W := Int.mul_comm W s
    omega
  have hle : 2 * (s - 1) * W - s * (s - 1) ≤ W * W - x * x := by
    have : 0 ≤ W - x := by change 0 ≤ W - (s - W); omega
    omega
  exact ⟨hid, hle⟩
