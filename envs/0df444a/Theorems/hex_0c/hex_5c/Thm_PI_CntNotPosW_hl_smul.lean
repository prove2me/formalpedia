-- Prove2me | Theorems.hex_0c.hex_5c.Thm_PI_CntNotPosW_hl_smul
-- name    : PI.CntNotPosW.hl_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:14:22.594198+00:00
-- url     : https://prove2.me/theorems/0c5c8b75-ad1d-4558-a4c1-6f9d7bbe6fd5
-- title:
--   Cnt Not Pos W: hl smul
-- statement:
--   The Cnt Not Pos W construction uses the hl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L21-L22

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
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
variable (S : HSpace E)

theorem PI.CntNotPosW.hl_smul (c : E) (x z : S.V) : S.hT (c • x) z = star c * S.hT x z := by sorry
