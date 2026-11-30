-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepFull.WTwo_invariant
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:07:44.928859+00:00
-- url     : https://prove2.me/submissions/fde7b712-fd55-487c-b3bb-02f643349477

-- Generated from ChapterLorentzRealRepFull.lean — solution of BookProof.ChapterLorentzRealRepFull.WTwo_invariant
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Theorems.hex_96.hex_ef.Thm_BookProof_ChapterLorentzRealRepFull_conj_inv_two
import Theorems.hex_fd.hex_41.Thm_BookProof_ChapterLorentzRealRepFull_castR_mem_WTwo
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_c6.hex_ed.Thm_BookProof_ChapterLorentzRealRep_conjL_apply
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRepFull



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module

set_option maxHeartbeats 1000000 in
theorem solution (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) :
    WTwo.map (conjL (castR S) (castR (cinv S))) ≤ WTwo := by

  apply Submodule.map_le_iff_le_comap.mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  simp only [w2R, conjL_apply, Submodule.mem_comap, SetLike.mem_coe]
  convert castR_mem_WTwo _ (conj_inv_two S hS i) using 1
  simp [castR_mul]
