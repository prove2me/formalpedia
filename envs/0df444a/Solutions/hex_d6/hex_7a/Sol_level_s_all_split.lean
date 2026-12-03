-- Prove2me | solution 1 for level_s_all_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:25.60442+00:00
-- url     : https://prove2.me/submissions/ac242a38-69b7-493d-bed3-3eddb4c69b59

import Mathlib
import Definitions.hex_4d.hex_8f.Def_Formalism_PeriodIntegrals_LevelKSplit
import Definitions.hex_86.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevelSAllOfHL
import Definitions.hex_b0.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergParabolicAll
import Definitions.hex_d8.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LeviPartAll
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Theorems.hex_57.hex_7b.Thm_PI_LevelKSplit_W_NCH_heisenberg_parabolic_all
import Theorems.hex_fe.hex_09.Thm_PI_LevelKSplit_W_NCL_levi_part_all
import Theorems.hex_68.hex_ac.Thm_PI_LevelKSplit_W_Top6_levelSplitting_of_heisenberg_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LevelKSplit.LevelSAll :=
  PI.LevelKSplit.W.Top6.levelSplitting_of_heisenberg_levi PI.LevelKSplit.W.NCH.heisenberg_parabolic_all
    PI.LevelKSplit.W.NCL.levi_part_all
