-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T20:59:34.043081+00:00
-- url     : https://prove2.me/submissions/e5e95e4c-af96-421e-a936-83375fcda410

-- Generated from ChapterLorentzRealRepDirect.lean — solution of BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant
import Mathlib
import Definitions.hex_85.hex_26.Def_ChapterLorentzRealRepDirect
import Theorems.hex_ed.hex_79.Thm_BookProof_ChapterLorentzRealRepFull_WTwo_invariant
import Theorems.hex_dd.hex_60.Thm_BookProof_ChapterLorentzRealRep_W10_invariant
import Theorems.hex_ef.hex_22.Thm_BookProof_ChapterLorentzRealRep_WHalf_invariant
import Theorems.hex_23.hex_c9.Thm_BookProof_ChapterLorentzRealRep_WPs_invariant
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRepDirect



open Matrix Module


open BookProof.ChapterLorentzRealRep BookProof.ChapterLorentzRealRepSum
open BookProof.ChapterLorentzRealRepFull
open BookProof.ChapterA3 BookProof.ChapterPinOmega

set_option maxHeartbeats 1000000 in
theorem solution (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) (i : Fin 4) :
    (WFam i).map (conjL (castR S) (castR (cinv S))) ≤ WFam i := by

  fin_cases i <;> simp only [WFam, 
    ]
  · exact WHalf_invariant S hS
  · exact W10_invariant S hS
  · exact WPs_invariant S hS
  · exact WTwo_invariant S hS
