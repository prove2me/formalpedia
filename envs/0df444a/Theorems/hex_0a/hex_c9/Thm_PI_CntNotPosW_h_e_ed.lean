-- Prove2me | Theorems.hex_0a.hex_c9.Thm_PI_CntNotPosW_h_e_ed
-- name    : PI.CntNotPosW.h_e_ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:38:15.305057+00:00
-- url     : https://prove2.me/theorems/0ac98918-bd11-5f8a-b109-d8827f5d9f4a
-- title:
--   Cnt Not Pos W: h e ed
-- statement:
--   The Cnt Not Pos W construction uses the h e ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L69-L79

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
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))

theorem PI.CntNotPosW.h_e_ed (hP : (Pm F F').det ≠ 0) (a b : Fin r) :
    S.hT (F.e a) (ed F F' b) = if a = b then 1 else 0 := by sorry
