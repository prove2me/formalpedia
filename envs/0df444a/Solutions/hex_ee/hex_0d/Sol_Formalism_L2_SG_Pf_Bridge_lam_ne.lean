-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.lam_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:44:05.353638+00:00
-- url     : https://prove2.me/submissions/ba0bface-9e9b-4550-a5b5-039002bca230

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_5b.hex_64.Thm_Formalism_L2_SG_Pf_Bridge_c_ne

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
theorem _root_.solution (hT : TrHyp F Qm Qim c) {sc : ℝ} (hsc : sc ≠ 0) (a : Fin (r + 1)) : lam c sc a ≠ 0 := by
  unfold lam
  split_ifs with h
  · exact mul_ne_zero (c_ne hT _) (pow_ne_zero _ (by exact_mod_cast hsc))
  · exact one_ne_zero
end Formalism.L2.SG.Pf.Bridge
