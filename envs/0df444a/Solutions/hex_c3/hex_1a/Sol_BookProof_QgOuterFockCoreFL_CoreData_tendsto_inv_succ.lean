-- Prove2me | solution 1 for BookProof.QgOuterFockCoreFL.CoreData.tendsto_inv_succ
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-02T02:37:40.374666+00:00
-- url     : https://prove2.me/submissions/2888e489-5618-448f-bbaf-d09208e2b47d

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

open Filter Topology in
theorem solution : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat
