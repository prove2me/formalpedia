-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.EnergyIntLoc.rmulE_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:08.462482+00:00
-- url     : https://prove2.me/submissions/f1c362a4-7a97-4fba-9e6a-5b632e7bb5c2

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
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
theorem solution (b bi : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hb : b * bi = 1)
    (hbi : bi * b = 1) : ⇑(rmulE (k := k) (r := r) b bi hb hbi) = Formalism.FourierDecayAlt.B.rmulF b := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
