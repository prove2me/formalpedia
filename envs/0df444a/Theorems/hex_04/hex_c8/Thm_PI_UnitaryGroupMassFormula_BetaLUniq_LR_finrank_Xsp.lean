-- Prove2me | Theorems.hex_04.hex_c8.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_finrank_Xsp
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.LR.finrank_Xsp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:41.713283+00:00
-- url     : https://prove2.me/theorems/04c8bae5-f5b1-5f2c-913b-a7a05f05e3a4
-- title:
--   LR: finrank Xsp
-- statement:
--   The LR construction uses the finrank Xsp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L74-L76

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.LR.finrank_Xsp {r : ℕ} {T : E} (F : LFlag S r T) : finrank E (Xsp F) = r := by sorry
