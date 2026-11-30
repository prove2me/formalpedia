-- Prove2me | solution 1 for BookProof.FockSchur.up_apply_prime
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T08:10:45.117246+00:00
-- url     : https://prove2.me/submissions/5941f54b-cf0f-4ce2-bde0-73b6577eeff6

-- Generated from ChapterFockSchurEsa.lean — solution of BookProof.FockSchur.up_apply'
import Mathlib
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Theorems.hex_00.hex_f9.Thm_BookProof_FockSecondQuantization_up_of_ne
import Theorems.hex_21.hex_cc.Thm_BookProof_FockSecondQuantization_up_self
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.YangMillsFriedrichs
open BookProof.FockSecondQuantization

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (j : ℕ) (α : Conf) (i : ℕ) : up j α i = α i + if i = j then 1 else 0 := by

  by_cases h : i = j
  · subst h; simp [up_self]
  · simp [up_of_ne _ h, h]
