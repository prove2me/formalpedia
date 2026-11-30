-- Prove2me | solution 1 for LefebvreVariations.condorcet_cycle_three_voters_twelve_profiles
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:58:45.691223+00:00
-- url     : https://prove2.me/submissions/ac67d0cb-42bf-4c6c-bcfe-f3eabea323d0

import Mathlib

theorem solution :
    (Finset.univ.filter (fun p : Fin 3 → Equiv.Perm (Fin 3) =>
      ∃ a b c : Fin 3,
        2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v a < p v b)).card ∧
        2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v b < p v c)).card ∧
        2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v c < p v a)).card)).card = 12 := by
  decide +kernel
