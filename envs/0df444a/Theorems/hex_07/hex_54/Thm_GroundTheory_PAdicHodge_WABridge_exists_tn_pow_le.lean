-- Prove2me | Theorems.hex_07.hex_54.Thm_GroundTheory_PAdicHodge_WABridge_exists_tn_pow_le
-- name    : GroundTheory.PAdicHodge.WABridge.exists_tn_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:02:55.031185+00:00
-- url     : https://prove2.me/theorems/0754362c-e561-58be-93e6-eaec5403fa17
-- title:
--   WABridge: exists tn pow le
-- statement:
--   The WABridge construction uses the exists tn pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L202-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L202-L228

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
variable {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
  {y : Fin m → (teichLift ℂ_[p] p).RobbaTilde}
  (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
    ∑ j, (p : (teichLift ℂ_[p] p).RobbaTilde) * ainfTilde p (C i j) * y j)
  (ha : ∀ i, y i ∈ allRad p)
include hy

theorem GroundTheory.PAdicHodge.WABridge.exists_tn_pow_le (i : Fin m) (r : Set.Ioo (0 : ℝ) 1) :
    ∃ j, tn (ha i) r ^ p ≤ (r : ℝ) ^ p * tn (ha j) ((frob ℂ_[p] p).powRadius r) := by sorry
