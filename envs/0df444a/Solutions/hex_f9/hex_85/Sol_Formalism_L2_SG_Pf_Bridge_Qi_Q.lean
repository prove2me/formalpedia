-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.Qi_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:40.464537+00:00
-- url     : https://prove2.me/submissions/3a7ccb64-310e-4eee-80d8-9995dc9860d0

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hT : TrHyp F Qm Qim c) (x : Fin (2 * r + k + 1) → ℂ) : Qim *ᵥ (Qm *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hT.h1, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.Bridge
