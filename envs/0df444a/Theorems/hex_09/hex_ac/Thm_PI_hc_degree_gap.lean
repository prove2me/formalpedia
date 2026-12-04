-- Prove2me | Theorems.hex_09.hex_ac.Thm_PI_hc_degree_gap
-- name    : PI.hc_degree_gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:59.488751+00:00
-- url     : https://prove2.me/theorems/09ac25de-9839-5ab7-8b06-2cea8c40e605
-- title:
--   PI: hc degree gap
-- statement:
--   The PI construction uses the hc degree gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/HCFdegRGap.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/HCFdegRGap.lean#L10-L11

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI

theorem PI.hc_degree_gap : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap := by sorry
