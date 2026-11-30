-- Prove2me | Theorems.hex_03.hex_bb.Thm_PI_CntNotPosW_zhat_apply
-- name    : PI.CntNotPosW.zhat_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:06:59.752167+00:00
-- url     : https://prove2.me/theorems/03bbb901-d142-53e6-87de-42bc0ced1d8d
-- title:
--   Cnt Not Pos W: zhat apply
-- statement:
--   The Cnt Not Pos W construction uses the zhat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L13-L14

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}

theorem PI.CntNotPosW.zhat_apply (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (a b : Fin (r + 1)) :
    Zhat F F' a b = S.hT (F.fvec a) (F'.fvec b) := by sorry
