-- Prove2me | solution 1 for N4Code.Y5LowCond_c3one_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:12.980636+00:00
-- url     : https://prove2.me/submissions/1279dca7-cef8-42b1-90c7-821fc100d780

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_be.hex_22.Thm_N4Code_odd_choose_le_middle_low
import Theorems.hex_1c.hex_e4.Thm_N4Code_Y5LowCond_c3one_imp_region
import Theorems.hex_9f.hex_86.Thm_N4Code_Y5LowCond_c3one_w5_unique

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w1 w6 : ℕ)
    (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hodd5 : Odd (count C 5)) :
    (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5LowCondC3one C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) ≤
      if count C 6 + 3 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 + 2 ≤ count C 1 + count C 6 then
        Nat.choose (count C 5) ((count C 5 - 1) / 2)
      else 0 := by
  by_cases hregion : count C 6 + 3 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 + 2 ≤ count C 1 + count C 6
  · rw [if_pos hregion]
    let s : Finset ℕ := Finset.Icc 0 (count C 5)
    let f : ℕ → ℕ := fun w5 => if Y5LowCondC3one C w1 w5 w6 then Nat.choose (count C 5) w5 else 0
    have hle_pointwise : ∀ w5 ∈ s.filter (fun w5 => Y5LowCondC3one C w1 w5 w6),
        f w5 ≤ Nat.choose (count C 5) ((count C 5 - 1) / 2) := by
      intro w5 hw5
      have hc : Y5LowCondC3one C w1 w5 w6 := (Finset.mem_filter.mp hw5).2
      have : f w5 = Nat.choose (count C 5) w5 := by simp [f, hc]
      rw [this]
      exact odd_choose_le_middle_low hodd5
    have hcard : (s.filter (fun w5 => Y5LowCondC3one C w1 w5 w6) |>.card) ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact (Y5LowCond_c3one_w5_unique C hb' ha').symm
    calc
      (∑ w5 ∈ s, f w5) =
          ∑ w5 ∈ s.filter (fun w5 => Y5LowCondC3one C w1 w5 w6), f w5 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w5 hw5
        have hc : Y5LowCondC3one C w1 w5 w6 := (Finset.mem_filter.mp hw5).2
        simp [f, hc]
      _ ≤ (s.filter (fun w5 => Y5LowCondC3one C w1 w5 w6) |>.card) *
            Nat.choose (count C 5) ((count C 5 - 1) / 2) := by
        simpa [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (s.filter (fun w5 => Y5LowCondC3one C w1 w5 w6)) f
            (Nat.choose (count C 5) ((count C 5 - 1) / 2)) hle_pointwise
      _ ≤ 1 * Nat.choose (count C 5) ((count C 5 - 1) / 2) := by
        exact Nat.mul_le_mul_right _ hcard
      _ = Nat.choose (count C 5) ((count C 5 - 1) / 2) := by simp
  · rw [if_neg hregion]
    have hsum0 : (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5LowCondC3one C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w5 hw5
      by_cases hc : Y5LowCondC3one C w1 w5 w6
      · rw [if_pos hc]
        have hreg := Y5LowCond_c3one_imp_region C w1 w5 w6 hw1le hw6le hc
        exact False.elim (hregion ⟨hreg.1, hreg.2⟩)
      · rw [if_neg hc]
    exact le_of_eq hsum0
end N4Code
