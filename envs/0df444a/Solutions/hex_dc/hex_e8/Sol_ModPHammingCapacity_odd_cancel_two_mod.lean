-- Prove2me | solution 1 for ModPHammingCapacity.odd_cancel_two_mod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:18:40.355472+00:00
-- url     : https://prove2.me/submissions/b9b351a5-2bba-4669-a8df-2694172e97d7

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (p : Nat) (hp_odd : p % 2 = 1) (s : Int)
    (hanti : (s + s) % (p : Int) = 0) : s % (p : Int) = 0 := by
  have h : (p:Int) ∣ s + s := Int.dvd_of_emod_eq_zero hanti
  obtain ⟨q, hq⟩ : ∃ q : Nat, p + 1 = 2 * q := ⟨(p+1)/2, by omega⟩
  have h2 : (p:Int) ∣ (q:Int) * (s + s) := Dvd.dvd.mul_left h _
  have h3 : (p:Int) ∣ (p:Int) * s := Dvd.intro _ rfl
  have h4 : (p:Int) ∣ (q:Int) * (s + s) - (p:Int) * s := dvd_sub h2 h3
  have h5 : (q:Int) * (s + s) - (p:Int) * s = s := by
    have : ((p:Int) + 1) = 2 * q := by exact_mod_cast hq
    linear_combination (-s) * this
  rw [h5] at h4
  exact Int.emod_eq_zero_of_dvd h4
