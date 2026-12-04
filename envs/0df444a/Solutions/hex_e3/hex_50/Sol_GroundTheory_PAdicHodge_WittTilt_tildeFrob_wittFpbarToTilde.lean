-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.tildeFrob_wittFpbarToTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:21:34.596435+00:00
-- url     : https://prove2.me/submissions/3a0ef933-8b75-459a-be1e-73f7a8ad331e

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_2c.hex_46.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToTilde_apply
import Theorems.hex_ba.hex_3c.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToB_frobFrac
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d6.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_edagToTilde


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (x : WFrac p) :
    (frob ℂ_[p] p).tildeFrob (wittFpbarToTilde p x) = wittFpbarToTilde p (frobFrac p x) := by
  rw [wittFpbarToTilde_apply, TeichLift.TeichFrob.tildeFrob_edagToTilde, wittFpbarToTilde_apply]
  congr 1
  exact Subtype.ext (wittFpbarToB_frobFrac x).symm
end GroundTheory.PAdicHodge.WittTilt
