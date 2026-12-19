-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.wittFpbarToBCrisPlus_frobFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:02:55.309082+00:00
-- url     : https://prove2.me/submissions/1b996aa9-bece-47b3-a6e2-28aeb393b606

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_17.hex_47.Thm_GroundTheory_PAdicHodge_EigenWitt_map_frobenius_comm
import Theorems.hex_a2.hex_08.Thm_GroundTheory_PAdicHodge_WittTilt_frobFrac_algebraMap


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (x : WFrac p) :
    wittFpbarToBCrisPlus p (frobFrac p x) = phiPlus ℂ_[p] p (wittFpbarToBCrisPlus p x) := by
  have : (wittFpbarToBCrisPlus p).comp (frobFrac p) =
      (phiPlus ℂ_[p] p).comp (wittFpbarToBCrisPlus p) :=
    IsLocalization.ringHom_ext (nonZeroDivisors W̄) (RingHom.ext fun w => by
      show wittFpbarToBCrisPlus p (frobFrac p (algebraMap W̄ (WFrac p) w)) =
        phiPlus ℂ_[p] p (wittFpbarToBCrisPlus p (algebraMap W̄ (WFrac p) w))
      rw [frobFrac_algebraMap, wittFpbarToBCrisPlus_algebraMap, wittFpbarToBCrisPlus_algebraMap,
        phiPlus_algebraMap, phi_algebraMap, WittVector.frobeniusEquiv_apply, wittToAInf,
        map_frobenius_comm])
  exact RingHom.congr_fun this x
end GroundTheory.PAdicHodge.WittTilt
