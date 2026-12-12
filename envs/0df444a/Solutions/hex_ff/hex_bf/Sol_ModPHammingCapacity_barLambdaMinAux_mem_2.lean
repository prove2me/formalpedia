-- Prove2me | solution 2 for ModPHammingCapacity.barLambdaMinAux_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:55:42.141327+00:00
-- url     : https://prove2.me/submissions/cfd0e854-df96-425b-afd7-0fb2c9c3067d

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (n : Nat) :
    ∀ m : Nat, 1 ≤ m → ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ barLambdaMinAux n m = barLambdaP3 n k
  | 0, hm => False.elim (Nat.not_succ_le_zero 0 hm)
  | 1, _ => ⟨1, Nat.le_refl 1, Nat.le_refl 1, rfl⟩
  | m + 2, _ =>
      let ih := solution n (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      match ih with
      | ⟨k, hk1, hkm, hkeq⟩ =>
          if hle : barLambdaMinAux n (m + 1) ≤ barLambdaP3 n (m + 2) then
            ⟨k, hk1, Nat.le_succ_of_le hkm, by
              change (if barLambdaMinAux n (m + 1) ≤ barLambdaP3 n (m + 2) then
                        barLambdaMinAux n (m + 1) else barLambdaP3 n (m + 2)) = barLambdaP3 n k
              simp only [hle, ↓reduceIte]; exact hkeq⟩
          else
            ⟨m + 2, Nat.succ_le_succ (Nat.zero_le (m + 1)), Nat.le_refl (m + 2), by
              change (if barLambdaMinAux n (m + 1) ≤ barLambdaP3 n (m + 2) then
                        barLambdaMinAux n (m + 1) else barLambdaP3 n (m + 2)) = barLambdaP3 n (m + 2)
              simp only [hle, ↓reduceIte]⟩
