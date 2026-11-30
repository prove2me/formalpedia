-- Prove2me | Theorems.hex_32.hex_2b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_lieN_transport
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.lieN_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:39.880793+00:00
-- url     : https://prove2.me/theorems/322bdef4-b86e-57e7-87d4-324347c55c80
-- title:
--   Unitary Group Mass Formula: lie N transport
-- statement:
--   The Unitary Group Mass Formula construction uses the lie N transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L70-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L70-L97

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.lieN_transport (F₁ : FlagG S r T) (F₂ : FlagG S r T') (g : S.V ≃ₗ[E] S.V)
    (hg : ∀ u v, S.hT (g u) (g v) = S.hT u v)
    (hXa : ∀ a v, v ∈ F₂.Xa a ↔ g.symm v ∈ F₁.Xa a) (hX : ∀ v, v ∈ F₂.X ↔ g.symm v ∈ F₁.X)
    {Y : S.V →ₗ[E] S.V} (hY : Y ∈ F₁.LieN) : cg g Y ∈ F₂.LieN := by sorry
