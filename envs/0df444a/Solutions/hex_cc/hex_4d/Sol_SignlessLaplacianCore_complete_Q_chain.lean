-- Prove2me | solution 1 for SignlessLaplacianCore.complete_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:16:49.945518+00:00
-- url     : https://prove2.me/submissions/64d20fc1-b455-487d-adf6-f1e3271a8d42

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n : Nat) :
    (n - 2) ∣ 2 * (n - 1) * (n - 2) := by
  exact Nat.dvd_mul_left _ _
