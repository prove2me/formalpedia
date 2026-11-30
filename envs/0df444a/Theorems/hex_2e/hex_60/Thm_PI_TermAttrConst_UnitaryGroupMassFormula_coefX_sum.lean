-- Prove2me | Theorems.hex_2e.hex_60.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_coefX_sum
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.coefX_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:33:25.082685+00:00
-- url     : https://prove2.me/theorems/2e60ad07-5bf1-489c-8f3e-0c48cf1480a5
-- title:
--   Unitary Group Mass Formula: coef X sum
-- statement:
--   The Unitary Group Mass Formula construction uses the coef X sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L25-L30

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

theorem PI.TermAttrConst.UnitaryGroupMassFormula.coefX_sum (F : FlagG S r T) (c : Fin r → E) (i : Fin r) : F.coefX (∑ j, c j • F.e j) i = c i := by sorry
