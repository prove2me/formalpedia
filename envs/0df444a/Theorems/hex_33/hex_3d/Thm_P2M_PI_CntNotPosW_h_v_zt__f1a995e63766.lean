-- Prove2me | Theorems.hex_33.hex_3d.Thm_P2M_PI_CntNotPosW_h_v_zt__f1a995e63766
-- name    : P2M_PI_CntNotPosW_h_v_zt__f1a995e63766
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:32:33.543522+00:00
-- url     : https://prove2.me/theorems/333d8d4a-8495-451f-9c49-05f10d9b4af1
-- title:
--   P2 M PI Cnt Not Pos W h v zt  f1a995e63766: P2 M PI Cnt Not Pos W h v zt  f1a995e63766
-- statement:
--   The P2 M PI Cnt Not Pos W h v zt  f1a995e63766 construction uses the P2 M PI Cnt Not Pos W h v zt  f1a995e63766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L145-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L145-L146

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

theorem P2M_PI_CntNotPosW_h_v_zt__f1a995e63766 (hP : (Pm F F').det ≠ 0) (a : Fin r) : S.hT (vv F F' a) (zt' F F') = 0 := by sorry

alias «PI».«CntNotPosW».«h_v_zt'» := P2M_PI_CntNotPosW_h_v_zt__f1a995e63766
