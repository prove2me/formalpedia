-- Prove2me | solution 1 for SignlessLaplacianCore.chebU_mono_and_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:19:35.815345+00:00
-- url     : https://prove2.me/submissions/e046b914-ac7a-4958-a11d-1a868a3f29f3

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (k : Nat) :
    chebU k ≤ chebU (k + 1) ∧ chebU k % 2 = 1 ∧ chebU (k + 1) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : chebU (k + 1 + 1) = 4 * chebU (k + 1) - chebU k := rfl
    exact ⟨by omega, ih.2.2, by omega⟩
