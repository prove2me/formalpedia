-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.threshold_of_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:18:47.003136+00:00
-- url     : https://prove2.me/submissions/faffdb96-622e-4867-ac7d-9fb91a4125f1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_55.hex_29.Def_PinwheelDensity_ExactRange_coreP
import Theorems.hex_4d.hex_3b.Thm_PinwheelDensity_ExactRange_prop_2_3

-- ===== Solutions/Lib/Glue3.lean

section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.Glue3

open PinwheelDensity.ExactRange

/-- **Threshold glue**: the guarantee at `c m` with the sharpness of Proposition 2.3 gives the
supremum and its attainment. -/
theorem threshold_of_guarantee (m : ℕ) (hm : 1 ≤ m) (hG : Guarantee m (c m)) :
    G m = ((c m : ℚ) : ℝ) ∧ IsGreatest (ThresholdSet m) ((c m : ℚ) : ℝ) := by
  have hgreat : IsGreatest (ThresholdSet m) ((c m : ℚ) : ℝ) := by
    refine ⟨?_, ?_⟩
    · intro A hA hd
      exact hG A hA (by exact_mod_cast hd)
    · intro δ hδ
      by_contra hlt
      push Not at hlt
      -- choose x with 1/x ≤ δ - c m and x ≥ m
      obtain ⟨x, hx⟩ := exists_nat_gt (1 / (δ - ((c m : ℚ) : ℝ)))
      set y := max x m + 1 with hy
      have hpos : (0 : ℝ) < δ - ((c m : ℚ) : ℝ) := by linarith
      have hy1 : 1 ≤ y := by omega
      have hym : m ≤ y := by omega
      have hsharp := (prop_2_3 m hm).1 y hy1
      apply hsharp.1
      apply hδ
      · intro a ha
        simp only [sharpCore, List.mem_append, List.mem_cons, List.mem_replicate] at ha
        rcases ha with (rfl | ⟨-, rfl⟩) | ha
        · exact ⟨hm, le_refl _⟩
        · exact ⟨by omega, by omega⟩
        · simp at ha; subst ha; exact ⟨hy1, hym⟩
      · rw [hsharp.2]
        push_cast
        have hyR : (x : ℝ) < y := by
          have : x < y := by omega
          exact_mod_cast this
        have hxpos : (0 : ℝ) < x := lt_of_le_of_lt (by positivity) hx
        have : (1 : ℝ) / y ≤ δ - ((c m : ℚ) : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          rw [div_lt_iff₀ hpos] at hx
          nlinarith
        linarith
  exact ⟨hgreat.csSup_eq, hgreat⟩

end PinwheelDensity.ExactRange.Cover.Glue3
end

open PinwheelDensity.ExactRange in
theorem solution (m : ℕ) (hm : 1 ≤ m) (hG : Guarantee m (c m)) :
    G m = ((c m : ℚ) : ℝ) ∧ IsGreatest (ThresholdSet m) ((c m : ℚ) : ℝ) :=
  PinwheelDensity.ExactRange.Cover.Glue3.threshold_of_guarantee m hm hG
