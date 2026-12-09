-- Prove2me | solution 2 for SignlessLaplacianCore.complete_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:18:47.619928+00:00
-- url     : https://prove2.me/submissions/4a49d9c2-941a-4fea-ad34-1a4d4027fc6b

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n : Nat) :
    (n - 2) ∣ 2 * (n - 1) * (n - 2) :=
  Nat.dvd_mul_left (n - 2) (2 * (n - 1))
