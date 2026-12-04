-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.iotaPlus_pInv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:54.651932+00:00
-- url     : https://prove2.me/submissions/e27b5f41-9fb6-4769-91ab-af1f2e2acba0

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_c0.hex_31.Thm_GroundTheory_PAdicHodge_WABridge_natCast_mul_pInv
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution : iotaPlus ℂ_[p] p (pInv p) * (p : 𝔹) = 1 := by
  rw [← map_natCast (iotaPlus ℂ_[p] p), ← map_mul, mul_comm, natCast_mul_pInv, map_one]
end GroundTheory.PAdicHodge.WABridge
