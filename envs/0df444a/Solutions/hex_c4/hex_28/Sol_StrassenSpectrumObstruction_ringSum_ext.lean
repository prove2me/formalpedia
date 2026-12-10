-- Prove2me | solution 1 for StrassenSpectrumObstruction.ringSum_ext
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:43:57.490405+00:00
-- url     : https://prove2.me/submissions/fd8d7ed6-a323-44ad-9059-1c9af6a0d4f2

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) :
    ∀ (n : Nat) (f g : Fin n → K), (∀ i, f i = g i) → ringSum R n f = ringSum R n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      simp only [ringSum]
      rw [solution R k _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]
