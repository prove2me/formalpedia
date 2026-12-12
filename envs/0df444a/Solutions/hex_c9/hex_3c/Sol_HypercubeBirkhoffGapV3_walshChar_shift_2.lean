-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.walshChar_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:34:36.750597+00:00
-- url     : https://prove2.me/submissions/30ce6910-7a2a-498e-ad48-e6cd6b37b536

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_59.hex_0b.Thm_HypercubeBirkhoffGapV3_spinBit_low

open HypercubeBirkhoffGapV3

theorem solution (S k L : Nat) : walshChar S (k + 2 ^ L) L = walshChar S k L := by
  have haux : ∀ m, m ≤ L → walshChar S (k + 2 ^ L) m = walshChar S k m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [walshChar, ih (by omega), spinBit_low k m L (by omega)]
  exact haux L (Nat.le_refl L)
