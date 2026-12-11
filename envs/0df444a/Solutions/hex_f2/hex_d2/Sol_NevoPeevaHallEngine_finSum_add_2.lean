-- Prove2me | solution 2 for NevoPeevaHallEngine.finSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:55:35.29382+00:00
-- url     : https://prove2.me/submissions/e225e2f2-71b1-45ea-8da8-40c4a59a6b54

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by rfl
  | k + 1, f, g => by
      simp only [finSum]
      rw [solution k]
      omega
