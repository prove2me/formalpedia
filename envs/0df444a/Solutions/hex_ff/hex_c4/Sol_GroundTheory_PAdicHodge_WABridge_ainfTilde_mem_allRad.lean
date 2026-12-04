-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.ainfTilde_mem_allRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:40.812551+00:00
-- url     : https://prove2.me/submissions/14550ff0-c462-46b4-9a7d-586c6904f613

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_54.hex_0c.Thm_GroundTheory_PAdicHodge_WABridge_ainfTilde_eq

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
theorem _root_.solution (a : AInf ℂ_[p] p) : ainfTilde p a ∈ allRad p :=
  mem_allRad.2 fun ρ => ⟨_, (ainfTilde_eq ρ a).symm⟩
end GroundTheory.PAdicHodge.WABridge
