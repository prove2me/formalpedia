-- Prove2me | Theorems.hex_18.hex_5f.Thm_P2M_PI_CntNotPosW_h_zt__zt__b6cfeb57a426
-- name    : P2M_PI_CntNotPosW_h_zt__zt__b6cfeb57a426
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:29:34.091618+00:00
-- url     : https://prove2.me/theorems/185f43d2-2ddc-44fe-8077-bbf5bae4b229
-- title:
--   P2 M PI Cnt Not Pos W h zt  zt  b6cfeb57a426: P2 M PI Cnt Not Pos W h zt  zt  b6cfeb57a426
-- statement:
--   The P2 M PI Cnt Not Pos W h zt  zt  b6cfeb57a426 construction uses the P2 M PI Cnt Not Pos W h zt  zt  b6cfeb57a426 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L133-L140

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

theorem P2M_PI_CntNotPosW_h_zt__zt__b6cfeb57a426 : S.hT (zt' F F') (zt' F F') = -(T' : E) := by sorry

alias «PI».«CntNotPosW».«h_zt'_zt'» := P2M_PI_CntNotPosW_h_zt__zt__b6cfeb57a426
