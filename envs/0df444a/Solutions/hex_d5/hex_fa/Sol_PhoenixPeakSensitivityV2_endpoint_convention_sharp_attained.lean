-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.endpoint_convention_sharp_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:45:58.443101+00:00
-- url     : https://prove2.me/submissions/0e2ba09c-4340-4f1c-9f83-16455c09451a

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_8b.hex_a9.Thm_PhoenixPeakSensitivityV2_iabs_of_nonneg
import Theorems.hex_0c.hex_bb.Thm_PhoenixPeakSensitivityV2_window_sum_shift_one_telescope

open PhoenixPeakSensitivityV2

theorem solution (lo hi : Int) (hle : lo ≤ hi) (t W : Nat) (hW : 1 ≤ W) :
    ∃ p : Nat → Int, (∀ i, lo ≤ p i ∧ p i ≤ hi) ∧
      iabs (windowSum p (t + 1) W - windowSum p t W) = hi - lo := by
  refine ⟨fun i => if i < t + W then lo else hi, ?_, ?_⟩
  · intro i; dsimp only; split <;> omega
  · rw [window_sum_shift_one_telescope]
    have h1 : ¬ (t + W < t + W) := by omega
    have h2 : t < t + W := by omega
    simp only [h1, h2, ↓reduceIte]
    exact iabs_of_nonneg (by omega)
