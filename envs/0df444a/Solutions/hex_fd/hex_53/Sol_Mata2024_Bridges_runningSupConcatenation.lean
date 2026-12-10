-- Prove2me | solution 1 for Mata2024.Bridges.runningSupConcatenation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:19:55.50678+00:00
-- url     : https://prove2.me/submissions/ec1b7559-eb5b-4f8d-987a-1a128cb50e82

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (s u : ℝ≥0)
    (hB : BddAbove (X '' Icc 0 (s+u))) :
    LevyExtrema.SBA.runSup X (s+u)=max (LevyExtrema.SBA.runSup X s)
      (X s+LevyExtrema.SBA.runSup (fun t => X (s+t)-X s) u) := by
  unfold LevyExtrema.SBA.runSup
  obtain ⟨C, hC⟩ := hB
  have hCm : ∀ x ∈ Icc (0:ℝ≥0) (s+u), X x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have hb1 : BddAbove (X '' Icc 0 s) :=
    ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hCm x ⟨hx.1, hx.2.trans le_self_add⟩⟩
  have hb2 : BddAbove ((fun t => X (s+t)-X s) '' Icc 0 u) :=
    ⟨C - X s, by
      rintro _ ⟨x, hx, rfl⟩
      have := hCm (s+x) ⟨bot_le, add_le_add_right hx.2 s⟩
      simp only; linarith⟩
  have hn1 : (X '' Icc (0:ℝ≥0) s).Nonempty := ⟨X 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hn2 : ((fun t => X (s+t)-X s) '' Icc (0:ℝ≥0) u).Nonempty := ⟨_, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hn : (X '' Icc (0:ℝ≥0) (s+u)).Nonempty := ⟨X 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le hn
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ≤ s
    · exact le_max_of_le_left (le_csSup hb1 ⟨x, ⟨hx.1, h⟩, rfl⟩)
    · apply le_max_of_le_right
      have hx' : s + (x - s) = x := add_tsub_cancel_of_le (le_of_not_ge h)
      have hle : x - s ≤ u := by
        have := hx.2
        exact tsub_le_iff_left.mpr this
      have := le_csSup hb2 ⟨x - s, ⟨bot_le, hle⟩, rfl⟩
      simp only [hx'] at this
      linarith
  · apply max_le
    · exact csSup_le_csSup ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hCm x hx⟩ hn1
        (image_mono (Icc_subset_Icc le_rfl le_self_add))
    · have : sSup ((fun t => X (s+t)-X s) '' Icc (0:ℝ≥0) u) ≤ sSup (X '' Icc (0:ℝ≥0) (s+u)) - X s := by
        apply csSup_le hn2
        rintro _ ⟨x, hx, rfl⟩
        have := le_csSup ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hCm y hy⟩
          (show X (s+x) ∈ X '' Icc (0:ℝ≥0) (s+u) from ⟨s+x, ⟨bot_le, add_le_add_right hx.2 s⟩, rfl⟩)
        simp only; linarith
      linarith
