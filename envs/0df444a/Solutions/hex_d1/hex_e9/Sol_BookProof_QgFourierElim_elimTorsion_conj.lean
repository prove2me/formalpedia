-- Prove2me | solution 1 for BookProof.QgFourierElim.elimTorsion_conj
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T21:36:19.002197+00:00
-- url     : https://prove2.me/submissions/c164aacd-ce4e-4575-9a06-ecb8478a38fc

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.elimTorsion_conj
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Theorems.hex_ee.hex_70.Thm_BookProof_QgFourierElim_elimTorsion_eq_torsionCoef
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (k : Mom) (mu nu i : Fin 3) (z : CMode) :
    (starRingEnd ℂ) (elimTorsion k mu nu i z) = elimTorsion k mu nu i z := by

  rw [elimTorsion_eq_torsionCoef]
  split
  · exact torsionCoef_conj k mu nu i z
  · exact map_zero _
