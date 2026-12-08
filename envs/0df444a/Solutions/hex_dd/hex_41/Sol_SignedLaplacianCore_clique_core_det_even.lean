-- Prove2me | solution 1 for SignedLaplacianCore.clique_core_det_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:01:37.583483+00:00
-- url     : https://prove2.me/submissions/c6387120-77eb-4f98-90f6-04c85980d13d

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n m : Nat) :
    2 ∣ (2 * m * (m - 1) * n * (n - 2)) := by
  refine ⟨m * (m - 1) * n * (n - 2), ?_⟩
  simp only [Nat.mul_assoc]
