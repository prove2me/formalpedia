-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.inNuX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:02:37.055772+00:00
-- url     : https://prove2.me/submissions/e0c7517c-11ae-4d5e-a428-2e345f6e702b

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_e8.hex_15.Thm_Formalism_L2_SG_RealObj_InfCut_wt_cont
import Theorems.hex_78.hex_1a.Thm_Formalism_L2_SG_RealObj_inNuX_of_meas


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
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u u' : D.what₂.Word) (sc : ℝ) : InNuX X u u' sc :=
  inNuX_of_meas X u u' sc (wt_cont X u u').measurable
end Formalism.L2.SG.RealObj.InfCut
