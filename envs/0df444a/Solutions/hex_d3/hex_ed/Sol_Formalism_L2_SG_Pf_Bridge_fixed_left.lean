-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.fixed_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:48:50.249151+00:00
-- url     : https://prove2.me/submissions/77477fa9-ba4e-4db4-bc07-5bf549d1bd46

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_19.hex_30.Thm_Formalism_L2_SG_Pf_Bridge_isom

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
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) {x : Fin n → ℂ}
    (hx : H *ᵥ x = x) (w : Fin n → ℂ) : hJ ε x (H *ᵥ w) = hJ ε x w := by
  calc hJ ε x (H *ᵥ w) = hJ ε (H *ᵥ x) (H *ᵥ w) := by rw [hx]
    _ = hJ ε x w := isom hH x w
end Formalism.L2.SG.Pf.Bridge
