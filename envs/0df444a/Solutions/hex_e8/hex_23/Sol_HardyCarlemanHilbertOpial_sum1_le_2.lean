-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:23:13.064894+00:00
-- url     : https://prove2.me/submissions/fcd5c0ff-f4ee-4d2b-81f1-840a520f2238

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := solution n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega
