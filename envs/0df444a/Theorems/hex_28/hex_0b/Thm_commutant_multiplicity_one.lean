-- Prove2me | Theorems.hex_28.hex_0b.Thm_commutant_multiplicity_one
-- name    : commutant_multiplicity_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:14:15.800232+00:00
-- url     : https://prove2.me/theorems/280b92a0-1d42-419e-8a57-f8ffe3163db1
-- title:
--   commutant multiplicity one: commutant multiplicity one
-- statement:
--   The commutant multiplicity one construction uses the commutant multiplicity one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/CommMult.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/CommMult.lean#L8-L9

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_66.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_CommMultOf
import Definitions.hex_4b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_SchurStepAlt
import Definitions.hex_c4.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_InjStep
import Definitions.hex_65.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_IntegrableEntry
import Definitions.hex_7b.hex_65.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CommMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem commutant_multiplicity_one : PI.UMultOne.CommutantMult := by sorry
