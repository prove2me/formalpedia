-- Prove2me | Theorems.hex_27.hex_78.Thm_PI_NGStepBBW_haarIdx_of_open
-- name    : PI.NGStepBBW.haarIdx_of_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:57:08.107944+00:00
-- url     : https://prove2.me/theorems/277856d4-e05c-42e7-b542-97684eb268ab
-- title:
--   NGStep BBW: haar Idx of open
-- statement:
--   The NGStep BBW construction uses the haar Idx of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L149-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L149-L276

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict

theorem PI.NGStepBBW.haarIdx_of_open (hO : LocOOpen) : HaarIdx := by sorry
