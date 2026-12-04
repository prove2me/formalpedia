-- Prove2me | Theorems.hex_3d.hex_23.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_sum_sum__101da3c2f761
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_sum_sum__101da3c2f761
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:24.344665+00:00
-- url     : https://prove2.me/theorems/3d239512-af6f-5ab6-a748-1080b403e5eb
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL h J sum sum  101da3c2f761: P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL h J sum sum  101da3c2f761
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL h J sum sum  101da3c2f761 construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL h J sum sum  101da3c2f761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L14-L22

import Mathlib
import Definitions.hex_f4.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_GradedDegreeZeroIsLocal
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting

theorem P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_sum_sum__101da3c2f761 {n : ℕ} (ε : Fin n → Bool) {ι : Type} [Fintype ι] (a b : ι → ℂ) (x y : ι → Fin n → ℂ) :
    hJ ε (∑ j, a j • x j) (∑ k, b k • y k) = ∑ j, ∑ k, conj (a j) * b k * hJ ε (x j) (y k) := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«JacobianCoordinates».«JL».«hJ_sum_sum'» := P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_sum_sum__101da3c2f761
