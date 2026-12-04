-- Prove2me | solution 1 for P2M_GlobalTheory_PullHaarW_n_eq__16d16ff42a85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:46.042388+00:00
-- url     : https://prove2.me/submissions/5cf619c3-9ed5-4b27-b721-ecf6f3fffe75

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PullHaarW
open Formalism.L2.SG.RealObj
open Formalism.L2.SG.RealObj.InfCut.ProductExactness
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.PullHaarW
theorem _root_.solution : X.B.I.n = 2 * D.R.rS + D.R.k + 1 := by
  rw [X.n_eq, dimS_eq]
end GlobalTheory.PullHaarW
