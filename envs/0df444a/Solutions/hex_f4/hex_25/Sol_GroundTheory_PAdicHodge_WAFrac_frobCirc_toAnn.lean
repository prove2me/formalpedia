-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.frobCirc_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:09:42.053563+00:00
-- url     : https://prove2.me/submissions/bf1dd0c4-c3f3-4751-8f0b-2898d2733959

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_3b.hex_6e.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annFrob_toAnn
import Theorems.hex_39.hex_9e.Thm_GroundTheory_PAdicHodge_TeichLift_annRes_toAnn
import Theorems.hex_c9.hex_e6.Thm_GroundTheory_PAdicHodge_TeichLift_res_self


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (w : (𝓣).RobbaExt ρ1) :
    frobCirc p ρ1 ((𝓣).toAnn ρ1 (inRad p ρ1) w) =
      (𝓣).toAnn (circ p ρ1) (topRad (circ p ρ1)) ((𝔽).extFrob ρ1 w) := by
  rw [frobCirc, RingHom.comp_apply, TeichLift.TeichFrob.annFrob_toAnn, (𝓣).annRes_toAnn, (𝓣).res_self]
end GroundTheory.PAdicHodge.WAFrac
