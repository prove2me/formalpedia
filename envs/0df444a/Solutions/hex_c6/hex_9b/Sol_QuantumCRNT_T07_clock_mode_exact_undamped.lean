-- Prove2me | solution 1 for QuantumCRNT.T07_clock_mode_exact_undamped
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:35:35.043624+00:00
-- url     : https://prove2.me/submissions/9fde3898-1aeb-4b58-848f-17c6ee50a2ac

theorem solution (km w : Int) :
    2 * (0 * 0 - (-2 * w) * (-2 * w)) + km * 0 - 2 * w * (-2 * w) + 4 * (w * w) = 0 ∧
    4 * 0 * (-2 * w) + km * (-2 * w) + 2 * w * 0 + 2 * w * km = 0 := by
  have h1 : (-2 * w) * (-2 * w) = 4 * (w * w) := by
    have a : (-2 * w) * (-2 * w) = ((-2 : Int) * (-2)) * (w * w) := by ac_rfl
    rw [a]; rfl
  have h2 : 2 * w * (-2 * w) = -4 * (w * w) := by
    have a : 2 * w * (-2 * w) = ((2 : Int) * (-2)) * (w * w) := by ac_rfl
    rw [a]; rfl
  have h3 : km * (-2 * w) = -2 * (w * km) := by ac_rfl
  have h4 : 2 * w * km = 2 * (w * km) := by ac_rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; omega
  · rw [h3, h4]; omega
