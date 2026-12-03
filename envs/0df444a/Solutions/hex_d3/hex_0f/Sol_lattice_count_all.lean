-- Prove2me | solution 1 for lattice_count_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:20:53.828104+00:00
-- url     : https://prove2.me/submissions/c4ecf9fd-46d7-4e08-aa7f-92256872bdcf

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_33.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_Assemble
import Definitions.hex_f5.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexOf
import Definitions.hex_0a.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDet
import Definitions.hex_cd.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatCountG
import Theorems.hex_dd.hex_e8.Thm_PI_UnitaryGroupMassFormula_LCG_determinant_index_formula
import Theorems.hex_bf.hex_ce.Thm_PI_UnitaryGroupMassFormula_LCG_latCountAll_of_idx
import Theorems.hex_51.hex_31.Thm_PI_UnitaryGroupMassFormula_LCG_lattice_indexOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LatCountG.LatCountAll :=
  PI.UnitaryGroupMassFormula.LCG.latCountAll_of_idx PI.UnitaryGroupMassFormula.LCG.determinant_index_formula PI.UnitaryGroupMassFormula.LCG.lattice_indexOf
