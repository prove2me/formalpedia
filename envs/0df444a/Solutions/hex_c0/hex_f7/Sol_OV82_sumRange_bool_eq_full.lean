-- Prove2me | solution 1 for OV82.sumRange_bool_eq_full
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:47:30.151811+00:00
-- url     : https://prove2.me/submissions/95fb38ad-7f1c-4fe8-8bee-bf04cb3b8da6

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_3d.hex_de.Thm_OV82_sumRange_bool_bounds

open OV82

theorem solution (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) (hsum : sumRange g m = (m : Int) + 1) :
    ∀ k, k ≤ m → g k = 1 := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; exact hsum
  | succ m ih =>
    simp only [sumRange] at hsum
    have ⟨_, hhi⟩ := sumRange_bool_bounds g m (fun k hk => hbool k (by omega))
    have hlast : g (m + 1) = 1 := by
      rcases hbool (m + 1) (Nat.le_refl _) with h | h <;> omega
    have hrest : sumRange g m = (m : Int) + 1 := by omega
    intro k hk
    by_cases heq : k = m + 1
    · subst heq; exact hlast
    · exact ih (fun j hj => hbool j (by omega)) hrest k (by omega)
