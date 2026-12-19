-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.extFrob_normPtExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:15:37.382276+00:00
-- url     : https://prove2.me/submissions/56ebef1f-97d4-4eac-9bf6-f42263697d61

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_a6.hex_c0.Thm_GroundTheory_PAdicHodge_WAFrac_frob_toB_normPt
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (P : (𝓣).Pt) (ρ : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrob ρ ((𝓣).normPtExt P.2 ρ) =
      (𝓣).normPtExt (frobPt P).2 ((frob ℂ_[p] p).powRadius ρ) := by
  rw [normPtExt, (frob ℂ_[p] p).extFrob_coe, normPtExt]
  congr 1
  exact Subtype.ext (frob_toB_normPt P)
end GroundTheory.PAdicHodge.WAFrac
