-- Prove2me | solution 2 for SignlessLaplacianCore.mobius_odd_m_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:23:02.691004+00:00
-- url     : https://prove2.me/submissions/b4331c6b-ac5f-413d-a712-1bcc9dc8cf5c

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (m : Nat) :
    2 * chebV m ∣ 12 * chebV m := by
  refine ⟨6, ?_⟩
  rw [Nat.mul_comm (2 * chebV m) 6, ← Nat.mul_assoc]
