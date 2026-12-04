-- Prove2me | Theorems.hex_29.hex_d0.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:31:57.110153+00:00
-- url     : https://prove2.me/theorems/29d0922c-2f4e-54b8-8701-1100de6f0613
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries fam Sc last  852af07d0f0b: P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries fam Sc last  852af07d0f0b
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries fam Sc last  852af07d0f0b construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries fam Sc last  852af07d0f0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L48-L49

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b (sc : ℝ) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) : famSc sc e z (Fin.last r) = z := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«UnitaryIsometries».«famSc_last'» := P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
