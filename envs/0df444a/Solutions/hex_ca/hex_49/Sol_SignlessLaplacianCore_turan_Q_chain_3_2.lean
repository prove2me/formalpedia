-- Prove2me | solution 2 for SignlessLaplacianCore.turan_Q_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:19:26.578653+00:00
-- url     : https://prove2.me/submissions/2265f85b-a753-4020-a42e-255177c93afb

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n m : Nat) :
    (n - 1) * (m * m) ∣ (n - 1) * (n - 2) * (m * m) := by
  refine ⟨n - 2, ?_⟩
  rw [Nat.mul_assoc (n - 1) (n - 2), Nat.mul_comm (n - 2) (m * m), ← Nat.mul_assoc]
