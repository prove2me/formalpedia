-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_reverse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:41:49.390022+00:00
-- url     : https://prove2.me/submissions/0c9bc55f-7564-42a6-bfa2-9f7579a76ece

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_a5.hex_38.Thm_HardyCarlemanHilbertOpial_sum1_shift_head

open HardyCarlemanHilbertOpial

theorem solution (f g : Nat → Int) :
    ∀ M : Nat, (∀ k, 1 ≤ k → k ≤ M → g (M + 1 - k) = f k) → sum1 g M = sum1 f M
  | 0, _ => rfl
  | m + 1, hfg => by
    rw [sum1, sum1_shift_head f m]
    have h1 : g (m + 1) = f 1 := by
      have := hfg 1 (by omega) (by omega)
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub] at this; exact this
    have htail : sum1 g m = sum1 (fun k => f (k + 1)) m :=
      solution (fun k => f (k + 1)) g m (fun k hk1 hkm => by
        have := hfg (k + 1) (by omega) (by omega)
        have hsub : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
        rw [hsub] at this; exact this)
    rw [h1, htail]; omega
