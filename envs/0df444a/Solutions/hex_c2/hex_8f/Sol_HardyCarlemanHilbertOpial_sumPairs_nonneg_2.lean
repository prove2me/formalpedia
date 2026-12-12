-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:31:23.454797+00:00
-- url     : https://prove2.me/submissions/4df31f95-1574-42da-afc2-dc931e6f2449

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_e8.hex_23.Thm_HardyCarlemanHilbertOpial_sum1_le
import Theorems.hex_c2.hex_90.Thm_HardyCarlemanHilbertOpial_sum1_zero

open HardyCarlemanHilbertOpial

theorem solution {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n
  | 0 => by simp [sumPairs]
  | n + 1 => by
    simp only [sumPairs]
    have h1 := solution hg n
    have h2 : 0 ≤ sum1 (fun i => g i (n + 1)) n := by
      rw [← sum1_zero n]
      exact sum1_le n (fun i hi1 hin => hg i (n + 1) hi1 (by omega))
    omega
