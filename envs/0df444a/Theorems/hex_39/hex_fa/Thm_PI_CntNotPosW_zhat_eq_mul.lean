-- Prove2me | Theorems.hex_39.hex_fa.Thm_PI_CntNotPosW_zhat_eq_mul
-- name    : PI.CntNotPosW.zhat_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:06.739776+00:00
-- url     : https://prove2.me/theorems/39faf238-ab9b-58a3-90b5-174b2c20f78b
-- title:
--   Cnt Not Pos W: zhat eq mul
-- statement:
--   The Cnt Not Pos W construction uses the zhat eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L54-L60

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

theorem PI.CntNotPosW.zhat_eq_mul (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) :
    Zhat F F' = (Matrix.of fun a b => S.hT (F.fvec a) (gv F F' b)) * Um F F' := by sorry
