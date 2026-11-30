-- Prove2me | solution 1 for projection_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:50:45.688107+00:00
-- url     : https://prove2.me/submissions/3706f670-67c4-4774-9c9d-2014d77cb879

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_3b.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LengthIndex_IdxEqLen
import Definitions.hex_06.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjA
import Theorems.hex_d4.hex_25.Thm_division_index_calc
import Theorems.hex_2e.hex_8b.Thm_dvProjA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.Dv.ProjA := dvProjA_of division_index_calc
