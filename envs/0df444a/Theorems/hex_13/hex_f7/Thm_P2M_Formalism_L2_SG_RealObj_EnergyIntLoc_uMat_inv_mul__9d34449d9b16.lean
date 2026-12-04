-- Prove2me | Theorems.hex_13.hex_f7.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_inv_mul__9d34449d9b16
-- name    : P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_inv_mul__9d34449d9b16
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:03:53.841092+00:00
-- url     : https://prove2.me/theorems/13f7403c-d474-56b5-9046-bb8a9507dca9
-- title:
--   P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat inv mul  9d34449d9b16: P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat inv mul  9d34449d9b16
-- statement:
--   The P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat inv mul  9d34449d9b16 construction uses the P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat inv mul  9d34449d9b16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L42-L43

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_inv_mul__9d34449d9b16 {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by sorry

alias «Formalism».«L2».«SG».«RealObj».«EnergyIntLoc».«uMat_inv_mul'» := P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_inv_mul__9d34449d9b16
