-- Prove2me | solution 1 for CriticalSparseQ2.intSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:29:14.646704+00:00
-- url     : https://prove2.me/submissions/20d20377-4a66-4784-8172-0bb79a531f69

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f g : Nat → Int),
    (∀ k, k < m → f k = g k) → intSum m f = intSum m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [intSum]
      have h1 : intSum m f = intSum m g :=
        solution m f g (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 : f m = g m := h m (Nat.lt_succ_self m)
      rw [h1, h2]
