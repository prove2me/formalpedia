-- Prove2me | solution 2 for SignedLaplacianCore.biclique_bal_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:18.349385+00:00
-- url     : https://prove2.me/submissions/746e7e48-3612-442c-a7e1-75be6ee35ace

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (a : Nat) (ha : 4 ≤ a) :
    2 + 2 + (2 * a - 5) + 1 = 2 * a := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
