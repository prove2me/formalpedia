-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.transport_matrix_apply_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:30.359696+00:00
-- url     : https://prove2.me/submissions/7741a545-11d6-4b0d-b0ff-e81b550dae00

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Theorems.hex_48.hex_c5.Thm_Formalism_L2_SG_Pf_CarrierBase_trM_bv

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
theorem _root_.solution : m0X X u u' v *ᵥ rv X.B.I v (X.zR u') =
    ((√(Tw (D := D) u' / Tw (D := D) u) : ℝ) : ℂ) • rv X.B.I v (X.zR u) :=
  trM_bv _ _ (Sum.inr (Sum.inl ⟨⟩))
end Formalism.L2.SG.Pf.CarrierBase
