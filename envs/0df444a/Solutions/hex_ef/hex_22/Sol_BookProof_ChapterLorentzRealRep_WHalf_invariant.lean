-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRep.WHalf_invariant
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T20:57:08.290076+00:00
-- url     : https://prove2.me/submissions/51ce7803-704f-45d9-99e8-64bab151cc89

-- Generated from ChapterLorentzRealRep.lean — solution of BookProof.ChapterLorentzRealRep.WHalf_invariant
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Theorems.hex_6a.hex_e5.Thm_BookProof_ChapterLorentzRealRep_conj_inv_half
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_c6.hex_ed.Thm_BookProof_ChapterLorentzRealRep_conjL_apply
import Theorems.hex_04.hex_9f.Thm_BookProof_ChapterLorentzRealRep_castR_mem_WHalf
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRep



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega

set_option maxHeartbeats 1000000 in
theorem solution (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) :
    WHalf.map (conjL (castR S) (castR (cinv S))) ≤ WHalf := by

  apply Submodule.map_le_iff_le_comap.mpr;
  refine Submodule.span_le.mpr ?_;
  rintro _ ⟨ i, rfl ⟩;
  simp only [Submodule.comap_coe, bHalfR, Set.mem_preimage, conjL_apply, SetLike.mem_coe];
  rw [ ← castR_mul, ← castR_mul ];
  exact castR_mem_WHalf _ ( conj_inv_half S hS i )
