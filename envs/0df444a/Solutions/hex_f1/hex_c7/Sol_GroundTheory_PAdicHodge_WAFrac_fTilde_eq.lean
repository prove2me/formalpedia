-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.fTilde_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:21:20.200099+00:00
-- url     : https://prove2.me/submissions/a706f2de-6593-4fb1-9346-d2586dfcdcb3

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_d1.hex_43.Thm_GroundTheory_PAdicHodge_WAFrac_extFrob_fProd
import Theorems.hex_0c.hex_f4.Thm_GroundTheory_PAdicHodge_WAFrac_res_fProd
import Theorems.hex_85.hex_29.Thm_GroundTheory_PAdicHodge_WAFrac_ofRad_normPtExt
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (P0 : (𝓣).Pt) :
    fTilde P0 = (𝓣).edagToTilde (normPtE P0) * (frob ℂ_[p] p).tildeFrob (fTilde P0) := by
  unfold fTilde
  rw [(frob ℂ_[p] p).tildeFrob_ofRad, extFrob_fProd,
    ← (𝓣).ofRad_res ((frob ℂ_[p] p).powRadius_le_self (rhoMid p)), res_fProd, map_mul,
    ofRad_normPtExt]
end GroundTheory.PAdicHodge.WAFrac
