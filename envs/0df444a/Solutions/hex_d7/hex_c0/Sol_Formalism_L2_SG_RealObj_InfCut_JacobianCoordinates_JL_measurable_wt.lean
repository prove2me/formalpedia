-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.measurable_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:32.936377+00:00
-- url     : https://prove2.me/submissions/8940f017-008f-49b5-89fc-ec511045babd

import Mathlib
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_88.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BigCellDiagIff
import Theorems.hex_4e.hex_80.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_continuous_dl
import Theorems.hex_95.hex_33.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_continuous_gv
import Theorems.hex_ed.hex_8b.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_continuous_diag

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
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
theorem _root_.solution (r k : ℕ) (T T' : ℝ) : Measurable fun c : Fin (r + 1) → ℂ => wtLoc k T T' c := by
  have h1 : Continuous fun c : Fin (r + 1) → ℂ => Gv T T' (Matrix.diagonal c : MZ r) :=
    (continuous_gv T T').comp (continuous_diag r)
  have h2 := h1.measurable
  have h3 : ∀ l, Measurable fun c : Fin (r + 1) → ℂ => Dl (Matrix.diagonal c : MZ r) l :=
    fun l => ((continuous_dl l).comp (continuous_diag r)).measurable
  unfold wtLoc
  unfold JacV
  unfold modC
  fun_prop
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
