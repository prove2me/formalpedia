-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.extNorm_awayToExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:44:40.727312+00:00
-- url     : https://prove2.me/submissions/3bb6389c-fa51-4d94-a372-db65a31b108f

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm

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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (r : Set.Ioc (0 : ℝ) ρ) (a : 𝔸) :
    (𝓣).extNorm ρ r (awayToExt p ρ a) = gn ℂ_[p] p r a := by
  rw [awayToExt_apply, extNorm_coe]
  rfl
end GroundTheory.PAdicHodge.WABridge
