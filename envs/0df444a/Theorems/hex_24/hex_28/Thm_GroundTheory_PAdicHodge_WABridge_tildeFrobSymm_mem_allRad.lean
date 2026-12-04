-- Prove2me | Theorems.hex_24.hex_28.Thm_GroundTheory_PAdicHodge_WABridge_tildeFrobSymm_mem_allRad
-- name    : GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_allRad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:04:02.428053+00:00
-- url     : https://prove2.me/theorems/2428402b-4a1e-5d0d-ac1f-e6fb11192130
-- title:
--   WABridge: tilde Frob Symm mem all Rad
-- statement:
--   The WABridge construction uses the tilde Frob Symm mem all Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L37-L40

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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

theorem GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_allRad {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) :
    (frob ℂ_[p] p).tildeFrobSymm x ∈ allRad p := by sorry
