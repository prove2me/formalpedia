-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRep.WHalf_invariant_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T20:57:41.664176+00:00
-- url     : https://prove2.me/submissions/a6b9b22e-e6e1-4d92-b9c4-63387e1bd0a2

-- Generated from ChapterLorentzRealRep.lean — solution of BookProof.ChapterLorentzRealRep.WHalf_invariant_apply
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Theorems.hex_c6.hex_ed.Thm_BookProof_ChapterLorentzRealRep_conjL_apply
import Theorems.hex_ef.hex_22.Thm_BookProof_ChapterLorentzRealRep_WHalf_invariant
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRep



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega

set_option maxHeartbeats 1000000 in
theorem solution (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ WHalf) :
    castR S * A * castR (cinv S) ∈ WHalf := by

  have := WHalf_invariant S hS (Submodule.mem_map_of_mem hA)
  rwa [conjL_apply] at this
