-- Prove2me | solution 1 for BookProof.QgTruncationResolvent.secCore_dense
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-05T13:19:11.335358+00:00
-- url     : https://prove2.me/submissions/e432d73f-8bde-4b7d-8482-f1e53a50436e

-- Generated from ChapterQgTruncationResolvent.lean — solution of BookProof.QgTruncationResolvent.secCore_dense
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Theorems.hex_68.hex_7e.Thm_BookProof_DirectSumEsa_dsCore_dense
import Theorems.hex_c6.hex_08.Thm_BookProof_ScalaronEsa_ccDomain_dense
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.QgTruncationResolvent




open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa
open BookProof.ScalaronEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type*}

set_option maxHeartbeats 1000000 in

theorem solution :
    Dense ((secCore (ι := ι) : Submodule ℂ (Sec ι)) : Set (Sec ι)) :=
  dsCore_dense fun _ => ccDomain_dense
