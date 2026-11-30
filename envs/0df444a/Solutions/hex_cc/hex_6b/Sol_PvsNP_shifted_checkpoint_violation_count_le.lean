-- Prove2me | solution 1 for PvsNP.shifted_checkpoint_violation_count_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:03:22.984073+00:00
-- url     : https://prove2.me/submissions/c91efe02-f8c9-4f89-bf4c-5a970205faed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution {World : Type} (worlds : Finset World)
    (violations : World → Finset ℕ) (width gain : ℕ)
    (byShift : ∀ shift ∈ Finset.range width, gain ≤
      (worlds.filter fun w => shift ∈ (violations w).image (fun p => p % width)).card) :
    width * gain ≤ ∑ w ∈ worlds, (violations w).card := by
  classical
  let shifts (w : World) := (violations w).image (fun p => p % width)
  have seen (w : World) :
      ((Finset.range width).filter (fun shift => shift ∈ shifts w)).card ≤
        (violations w).card :=
    (Finset.card_le_card (by
      intro shift mem
      exact (Finset.mem_filter.mp mem).2)).trans Finset.card_image_le
  calc
    width * gain = ∑ _shift ∈ Finset.range width, gain := by simp
    _ ≤ ∑ shift ∈ Finset.range width, (worlds.filter fun w => shift ∈ shifts w).card :=
      Finset.sum_le_sum byShift
    _ = ∑ shift ∈ Finset.range width, ∑ w ∈ worlds,
          if shift ∈ shifts w then 1 else (0 : ℕ) := by simp
    _ = ∑ w ∈ worlds, ∑ shift ∈ Finset.range width,
          if shift ∈ shifts w then 1 else (0 : ℕ) := Finset.sum_comm
    _ = ∑ w ∈ worlds, ((Finset.range width).filter (fun a => a ∈ shifts w)).card := by
      exact Finset.sum_congr rfl fun w _ =>
        Finset.sum_boole (fun a => a ∈ shifts w) (Finset.range width)
    _ ≤ _ := Finset.sum_le_sum fun w _ => seen w
