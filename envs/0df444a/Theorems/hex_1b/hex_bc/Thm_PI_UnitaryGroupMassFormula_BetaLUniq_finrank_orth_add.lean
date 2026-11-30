-- Prove2me | Theorems.hex_1b.hex_bc.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_orth_add
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.finrank_orth_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:58:37.87781+00:00
-- url     : https://prove2.me/theorems/1bbcdc0b-8af4-4445-bdaa-a84759c0cf56
-- title:
--   Beta LUniq: finrank orth add
-- statement:
--   The Beta LUniq construction uses the finrank orth add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L16-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L16-L64

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_44.hex_1b.Def_Lemmata_GeneralBFactThirdRest_Imports
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem PI.UnitaryGroupMassFormula.BetaLUniq.finrank_orth_add (U : Submodule E S.V) :
    finrank E (orth S U) + finrank E U = finrank E S.V := by sorry
