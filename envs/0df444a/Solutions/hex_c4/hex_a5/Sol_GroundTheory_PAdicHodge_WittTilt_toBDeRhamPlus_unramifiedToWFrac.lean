-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.toBDeRhamPlus_unramifiedToWFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:07:54.633106+00:00
-- url     : https://prove2.me/submissions/7928424a-6735-4f76-a800-595a9c085139

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Theorems.hex_bf.hex_e3.Thm_GroundTheory_PAdicHodge_WittTilt_toBDeRhamPlus_wittFpbarToAway
import Theorems.hex_b2.hex_f0.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToBCrisPlus_unramifiedToWFrac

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
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (u : unramifiedClosure p) :
    toBDeRhamPlus (normInteger ℂ_[p]) p (wittFpbarToAway p (unramifiedToWFrac p u)) =
      algClToBdR p u := by
  rw [toBDeRhamPlus_wittFpbarToAway, wittFpbarToBCrisPlus_unramifiedToWFrac,
    iotaPlus_unramifiedToBCrisPlus]
end GroundTheory.PAdicHodge.WittTilt
