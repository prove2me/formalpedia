-- Prove2me | solution 2 for SignlessLaplacianCore.turan_Q_chain_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:19:37.878029+00:00
-- url     : https://prove2.me/submissions/03d86fa9-a747-44cc-8808-724155af6cbe

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n m : Nat) :
    (n - 1) * (n - 2) * (m * m) ∣ 2 * ((n - 1) * (n - 2) * (m * m)) :=
  Nat.dvd_mul_left _ 2
