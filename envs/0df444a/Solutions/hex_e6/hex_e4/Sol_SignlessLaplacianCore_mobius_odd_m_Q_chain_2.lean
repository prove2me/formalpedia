-- Prove2me | solution 1 for SignlessLaplacianCore.mobius_odd_m_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:19:33.20495+00:00
-- url     : https://prove2.me/submissions/a8d53f13-22d9-4507-ba1f-7d168269232b

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (m : Nat) :
    2 * chebV m ∣ 12 * chebV m := by
  exact ⟨6, by omega⟩
