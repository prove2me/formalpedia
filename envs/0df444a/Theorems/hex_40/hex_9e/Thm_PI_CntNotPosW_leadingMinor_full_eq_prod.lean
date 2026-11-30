-- Prove2me | Theorems.hex_40.hex_9e.Thm_PI_CntNotPosW_leadingMinor_full_eq_prod
-- name    : PI.CntNotPosW.leadingMinor_full_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:36:59.819988+00:00
-- url     : https://prove2.me/theorems/409ee7ac-ee86-5020-a0ae-3287d044384e
-- title:
--   Cnt Not Pos W: leading Minor full eq prod
-- statement:
--   The Cnt Not Pos W construction uses the leading Minor full eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L93-L95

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

theorem PI.CntNotPosW.leadingMinor_full_eq_prod (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (hP : (Pm F F').det ≠ 0) :
    leadMinorE (Zhat F F') (r + 1) = beta F F' * (Pm F F').det := by sorry
