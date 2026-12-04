-- Prove2me | Theorems.hex_3d.hex_08.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_dl_diagonal
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.dl_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:04.600247+00:00
-- url     : https://prove2.me/theorems/3d08d7ce-5b80-5d3b-8ede-74ae294f6e30
-- title:
--   JL: dl diagonal
-- statement:
--   The JL construction uses the dl diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BigCellDiagIff.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BigCellDiagIff.lean#L14-L18

import Mathlib
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_88.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BigCellDiagIff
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

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.dl_diagonal {r : ℕ} (c : Fin (r + 1) → ℂ) (l : ℕ) (h : l ≤ r + 1) :
    Dl (Matrix.diagonal c) l = ∏ i : Fin l, c (Fin.castLE h i) := by sorry
