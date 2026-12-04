-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.pow_mul_pUnit_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:42:37.707626+00:00
-- url     : https://prove2.me/submissions/9f2e9a11-d4aa-4cfe-a503-ab8b069d569a

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit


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
theorem _root_.solution (j : ℕ) :
    (p : 𝔸) ^ j * ((pUnit p ^ (-(j : ℤ)) : 𝔸ˣ) : 𝔸) = 1 := by
  have e : (p : 𝔸) ^ j = ((pUnit p ^ (j : ℤ) : 𝔸ˣ) : 𝔸) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pUnit, map_natCast]
  rw [e, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
end GroundTheory.PAdicHodge.WABridge
