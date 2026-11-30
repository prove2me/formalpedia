-- Prove2me | solution 1 for area_lattice_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:53:32.321035+00:00
-- url     : https://prove2.me/submissions/8dfa7212-3cb3-4c95-a5af-605389b436d3

import Mathlib
import Definitions.hex_6f.hex_e2.Def_Formalism_PeriodIntegrals_LatDefs
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
import Definitions.hex_1b.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeArea_ImConjMulCombo
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Theorems.hex_bb.hex_65.Thm_PI_AreaLatWork_areaLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.AreaLat := PI.AreaLatWork.areaLat
