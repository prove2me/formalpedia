-- Prove2me | Theorems.hex_00.hex_ca.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_wa_form
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.wa_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:24:53.328168+00:00
-- url     : https://prove2.me/theorems/00ca7bc7-c574-5d18-a7d6-a1152537febb
-- title:
--   Beta LUniq: wa form
-- statement:
--   The Beta LUniq construction uses the wa form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L94-L104

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ)
variable {S τ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.wa_form (hτ : ∀ a : E, τ (star a) = starRingEnd ℂ (τ a)) (u v : S.V) :
    τ (S.hT u v) = star (wa_cv S τ u) ⬝ᵥ ((S.gram.map τ) *ᵥ wa_cv S τ v) := by sorry
