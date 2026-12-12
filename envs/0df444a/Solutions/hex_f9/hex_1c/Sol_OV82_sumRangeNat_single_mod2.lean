-- Prove2me | solution 1 for OV82.sumRangeNat_single_mod2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:43:48.952468+00:00
-- url     : https://prove2.me/submissions/de32e581-d4d2-4a4d-9353-6f060b8a7d9b

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_48.hex_08.Thm_OV82_sumRangeNat_mod2_congr
import Theorems.hex_f0.hex_4e.Thm_OV82_sumRangeNat_zero

open OV82

theorem solution (f : Nat → Nat) (m idx : Nat)
    (hidx : idx ≤ m) (hother : ∀ j, j ≤ m → j ≠ idx → f j % 2 = 0) :
    sumRangeNat f m % 2 = f idx % 2 := by
  induction m with
  | zero =>
    have hi : idx = 0 := by omega
    subst hi; rfl
  | succ m ih =>
    simp only [sumRangeNat]
    by_cases heq : idx = m + 1
    · subst heq
      have hzero : sumRangeNat f m % 2 = 0 := by
        rw [sumRangeNat_mod2_congr f (fun _ => 0) m (fun j hj => hother j (by omega) (by omega)),
            sumRangeNat_zero]
      omega
    · have h1 := ih (by omega) (fun j hj hne => hother j (by omega) hne)
      have h2 := hother (m + 1) (Nat.le_refl _) (by omega)
      omega
