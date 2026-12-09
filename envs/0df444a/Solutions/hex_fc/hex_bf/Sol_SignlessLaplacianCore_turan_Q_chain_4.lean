-- Prove2me | solution 1 for SignlessLaplacianCore.turan_Q_chain_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:17:44.427162+00:00
-- url     : https://prove2.me/submissions/4649e5fd-eca1-41ae-a2b2-6c588ba2f744

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n m : Nat) :
    (n - 1) * (n - 2) * (m * m) ∣ 2 * ((n - 1) * (n - 2) * (m * m)) := by
  exact Nat.dvd_mul_left _ 2
