-- Prove2me | Theorems.hex_28.hex_8f.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_span_inf_toO
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.span_inf_toO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:11:30.414464+00:00
-- url     : https://prove2.me/theorems/288fca26-a9e5-49c6-9d86-18a8ff9aafc2
-- title:
--   Beta LUniq: span inf to O
-- statement:
--   The Beta LUniq construction uses the span inf to O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L70-L85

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.span_inf_toO (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (U : Submodule E S.V) :
    Submodule.span E ((Λ ⊓ toO S U : Submodule (𝓞 E) S.V) : Set S.V) = U := by sorry
