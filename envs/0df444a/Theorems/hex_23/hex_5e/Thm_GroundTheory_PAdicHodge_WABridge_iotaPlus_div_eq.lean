-- Prove2me | Theorems.hex_23.hex_5e.Thm_GroundTheory_PAdicHodge_WABridge_iotaPlus_div_eq
-- name    : GroundTheory.PAdicHodge.WABridge.iotaPlus_div_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:12.696398+00:00
-- url     : https://prove2.me/theorems/235e2599-e513-5eb7-8dae-5f135ae150a6
-- title:
--   WABridge: iota Plus div eq
-- statement:
--   The WABridge construction uses the iota Plus div eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L57-L61

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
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

theorem GroundTheory.PAdicHodge.WABridge.iotaPlus_div_eq {c : ACris ℂ_[p] p} {j : ℕ} {x : 𝔹}
    (h : (p : 𝔹) ^ j * x = ACris.iota ℂ_[p] p c) :
    iotaPlus ℂ_[p] p (algebraMap _ (BCrisPlus ℂ_[p] p) c * pInv p ^ j) = x := by sorry
