-- Prove2me | Theorems.hex_1c.hex_46.Thm_stabilizer_class_finite
-- name    : stabilizer_class_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:23:03.070162+00:00
-- url     : https://prove2.me/theorems/1c4622d8-51e2-592d-9167-6de2621c9699
-- title:
--   stabilizer class finite: stabilizer class finite
-- statement:
--   The stabilizer class finite construction uses the stabilizer class finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/InHHClassFin.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/InHHClassFin.lean#L21-L21

import Definitions.hex_c3.hex_8f.Def_Formalism_PeriodIntegrals_InHHClassFin
import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_0e.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_ClassSetFinIdx
import Definitions.hex_93.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_OneMemKg
import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_SigConj
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Definitions.hex_47.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_FrHformSumLeft
import Definitions.hex_67.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_CTFromBlocks
import Definitions.hex_6a.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_RtUnitaryOf
import Definitions.hex_52.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_LevelStep
import Definitions.hex_e8.hex_cc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InHHClassFin
import Theorems.hex_3c.hex_12.Thm_Formalism_UG_Final_SigConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem stabilizer_class_finite : PI.InHHClassFin.StabClassFinite := by sorry
