-- Prove2me | solution 1 for projection_kernel_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:47.182225+00:00
-- url     : https://prove2.me/submissions/5acf0989-fcb3-45a3-8e3e-5d3d6abf695a

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_a1.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSpans_SpanPowSmul
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_99.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjC
import Theorems.hex_83.hex_73.Thm_dvProjC_of
import Theorems.hex_d4.hex_25.Thm_division_index_calc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.Dv.ProjC := dvProjC_of division_index_calc
