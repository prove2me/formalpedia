-- Prove2me | solution 1 for SignedLaplacianCore.prism_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:09.694424+00:00
-- url     : https://prove2.me/submissions/c418f2fc-99ab-4cd7-bfa9-8ca32b487ba4

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (r : Nat) :
    4 * r + 1 + 1 = 2 * (2 * r + 1) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
