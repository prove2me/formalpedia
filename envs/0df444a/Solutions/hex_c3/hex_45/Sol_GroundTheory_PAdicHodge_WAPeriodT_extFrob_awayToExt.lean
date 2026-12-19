-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.extFrob_awayToExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:11:50.224881+00:00
-- url     : https://prove2.me/submissions/4137379c-1816-4017-ae76-a4dc91dd2fa7

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_fe.hex_77.Thm_GroundTheory_PAdicHodge_WAPeriodT_toB_phiAway
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob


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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (a : 𝔸) :
    (frob ℂ_[p] p).extFrob ρ (awayToExt p ρ a) =
      awayToExt p ((frob ℂ_[p] p).powRadius ρ) (ACris.phiAway ℂ_[p] p a) := by
  rw [awayToExt_apply, TeichLift.TeichFrob.extFrob_coe, awayToExt_apply]
  congr 1
  exact Subtype.ext (by rw [TeichLift.TeichFrob.coe_econFrob]; exact (toB_phiAway a).symm)
end GroundTheory.PAdicHodge.WAPeriodT
