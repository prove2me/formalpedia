-- Prove2me | solution 1 for BookProof.QgOuterFockCoreFL.CoreData.gcSeq_mem
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-02T03:32:11.806577+00:00
-- url     : https://prove2.me/submissions/8f87c132-6e6f-49e2-910e-7aee58631640

import Mathlib
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL

set_option autoImplicit false

universe u_1

open BookProof.QgOuterFockCoreFL BookProof.QgOuterFockCoreFL.CoreData BookProof.FarisLavine BookProof.DirectSumEsa BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.YangMillsFriedrichs BookProof.EsaClosure BookProof.QgHermiteOscillator BookProof.HermiteProductCore Filter Topology in
theorem solution {F : Type u_1} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (d : CoreData F) (x : d.C.dom) (k : ℕ) :
    ((d.gcSeq x k : d.C.dom) : F) ∈ d.C₀ := by
  exact (d.gc.approx x (1 / (k + 1)) (by positivity)).choose_spec.1
