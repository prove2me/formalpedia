-- Prove2me | solution 1 for SignlessLaplacianCore.turan_Q_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:17:42.026517+00:00
-- url     : https://prove2.me/submissions/c2cd15ea-24ea-420c-a741-dfb4aba8e3fc

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n m : Nat) :
    (n - 1) * (m * m) ∣ (n - 1) * (n - 2) * (m * m) := by
  exact Nat.mul_dvd_mul (Nat.dvd_mul_right (n - 1) (n - 2)) (Nat.dvd_refl _)
