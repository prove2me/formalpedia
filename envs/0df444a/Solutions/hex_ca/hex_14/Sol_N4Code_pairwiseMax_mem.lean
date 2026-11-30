-- Prove2me | solution 1 for N4Code.pairwiseMax_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:28.208756+00:00
-- url     : https://prove2.me/submissions/8f951fde-d714-450e-b25d-20c84690d283

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    ∃ i j : Fin 4, i ≠ j ∧ pairwiseMax C = hammingDist (row C i) (row C j) := by
  have hcases : pairwiseMax C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨1, by decide⟩) ∨
      pairwiseMax C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨2, by decide⟩) ∨
      pairwiseMax C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨3, by decide⟩) ∨
      pairwiseMax C = hammingDist (row C ⟨1, by decide⟩) (row C ⟨2, by decide⟩) ∨
      pairwiseMax C = hammingDist (row C ⟨1, by decide⟩) (row C ⟨3, by decide⟩) ∨
      pairwiseMax C = hammingDist (row C ⟨2, by decide⟩) (row C ⟨3, by decide⟩) := by
    unfold pairwiseMax
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h1⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, h2⟩
  · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, h3⟩
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, h4⟩
  · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide, h5⟩
  · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, h6⟩
end N4Code
