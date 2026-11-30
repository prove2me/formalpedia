-- Prove2me | solution 1 for stabSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:24:36.593423+00:00
-- url     : https://prove2.me/submissions/b0164447-1706-4106-99a4-4d4f5bf6ef70

import Definitions.hex_86.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_StabilizerSplittingOfParts
import Definitions.hex_d4.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_FixSub
import Definitions.hex_94.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_FixFlag
import Definitions.hex_d4.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_NilpotentOrthogonalComplement
import Definitions.hex_f1.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StabSplit
import Theorems.hex_b7.hex_1e.Thm_PI_StabSplit_FixW_fixed_point_subgroup
import Theorems.hex_8f.hex_c8.Thm_PI_StabSplit_fixed_point_subgroup
import Theorems.hex_d6.hex_02.Thm_PI_StabSplit_nilpotent_orthogonal_complement
import Theorems.hex_ee.hex_55.Thm_PI_StabSplit_stabilizer_splitting_of_parts
import Theorems.hex_0b.hex_95.Thm_PI_StabSplit_stabilizer_subgroup_flag
import Theorems.hex_e8.hex_c1.Thm_PI_StabSplit_unipotent_nilpotent_radical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C2.C1ii :=
  PI.StabSplit.stabilizer_splitting_of_parts PI.StabSplit.fixed_point_subgroup PI.StabSplit.stabilizer_subgroup_flag PI.StabSplit.unipotent_nilpotent_radical
    PI.StabSplit.nilpotent_orthogonal_complement
