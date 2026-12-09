-- Prove2me | solution 2 for CriticalSparseQ2.intSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:29:43.004804+00:00
-- url     : https://prove2.me/submissions/39e2d10c-85f6-42a4-965a-c016841c156b

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun k => f k + g k) = intSum m f + intSum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [intSum]
      rw [solution m f g]
      omega
