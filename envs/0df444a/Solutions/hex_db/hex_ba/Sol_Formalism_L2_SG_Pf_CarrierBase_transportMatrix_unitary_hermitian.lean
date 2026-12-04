-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.transportMatrix_unitary_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:07.872341+00:00
-- url     : https://prove2.me/submissions/f5e80456-7fcb-4206-93ba-cc4895f6a078

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Theorems.hex_1c.hex_e5.Thm_Formalism_L2_SG_Pf_CarrierBase_trM_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.CarrierBase
theorem _root_.solution : (m0X X u u' v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * m0X X u u' v = Formalism.REAL.Jm (X.B.I.ε v) :=
  trM_unitary _ _ rfl
end Formalism.L2.SG.Pf.CarrierBase
