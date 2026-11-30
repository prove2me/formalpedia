-- Prove2me | Theorems.hex_26.hex_5b.Thm_PI_NRL_exists_beta
-- name    : PI.NRL.exists_beta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:59.152436+00:00
-- url     : https://prove2.me/theorems/265ba094-02d1-549b-bb28-2cb5536e40e8
-- title:
--   NRL: exists beta
-- statement:
--   The NRL construction uses the exists beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/CoeCj.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/CoeCj.lean#L28-L59

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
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
open PI PI.NRL
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.NRL.exists_beta (P : HeightOneSpectrum (𝓞 E)) :
    ∃ β : E, (∀ p ∈ P.asIdeal, ∃ o : 𝓞 E, β * (p : E) = (o : E)) ∧
      ∀ s : 𝓞 E, s ∉ P.asIdeal → ∀ o : 𝓞 E, (s : E) * β ≠ (o : E) := by sorry
