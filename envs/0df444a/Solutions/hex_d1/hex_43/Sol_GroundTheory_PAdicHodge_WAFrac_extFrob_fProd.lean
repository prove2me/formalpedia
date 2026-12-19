-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.extFrob_fProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:19:12.437641+00:00
-- url     : https://prove2.me/submissions/648fef85-c9f7-435d-9932-b8ebcd279cb6

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_f9.hex_9b.Thm_GroundTheory_PAdicHodge_WAFrac_extFrob_normPtExt
import Theorems.hex_ac.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_map_prod
import Theorems.hex_57.hex_db.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb
import Theorems.hex_8a.hex_8b.Thm_GroundTheory_PAdicHodge_WAFrac_fInf_g
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob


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
theorem _root_.solution (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrob ρ0 (fInf P0 ρ0).prod =
      (fInf (frobPt P0) ((frob ℂ_[p] p).powRadius ρ0)).prod := by
  refine InfProd.map_prod _ _ _ ((frob ℂ_[p] p).continuous_extFrob ρ0) fun n => ?_
  rw [fInf_g, fInf_g, extFrob_normPtExt, ← ptSeq_succ, ptSeq_succ']
end GroundTheory.PAdicHodge.WAFrac
