-- Prove2me | Theorems.hex_32.hex_4e.Thm_PI_TCS_tr_XLam
-- name    : PI.TCS.tr_XLam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:09.2396+00:00
-- url     : https://prove2.me/theorems/324e2eff-08f3-530a-b29b-27f92b9ea5de
-- title:
--   TCS: tr XLam
-- statement:
--   The TCS construction uses the tr XLam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/MemSpanImageEquiv.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/MemSpanImageEquiv.lean#L106-L109

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {γ : S.V ≃ₗ[E] S.V}
variable {T' : E} {x F₂ : LFlag S r T'}

theorem PI.TCS.tr_XLam (Λ : Submodule (𝓞 E) S.V) (hΛ : Tr γ Λ Λ) (he : ∀ k, F₂.fl.e k = γ (x.fl.e k)) :
    Tr γ (XLam Λ F₂) (XLam Λ x) := by sorry
