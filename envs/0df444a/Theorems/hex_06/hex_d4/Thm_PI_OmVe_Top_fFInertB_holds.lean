-- Prove2me | Theorems.hex_06.hex_d4.Thm_PI_OmVe_Top_fFInertB_holds
-- name    : PI.OmVe.Top.fFInertB_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:06:53.585165+00:00
-- url     : https://prove2.me/theorems/06d4145b-fb9d-51ac-958a-072dac44ecd8
-- title:
--   Top: f FInert B holds
-- statement:
--   The Top construction uses the f FInert B holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFInertBHolds.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFInertBHolds.lean#L7-L7

import Mathlib
import Definitions.hex_ab.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHoldsAlt
import Definitions.hex_ad.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFSplitBHolds
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Theorems.hex_ca.hex_0f.Thm_PI_OmVe_fFInertB_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.OmVe PI.OmVe.Top

theorem PI.OmVe.Top.fFInertB_holds : PI.OmVd.FFInertB := by sorry
