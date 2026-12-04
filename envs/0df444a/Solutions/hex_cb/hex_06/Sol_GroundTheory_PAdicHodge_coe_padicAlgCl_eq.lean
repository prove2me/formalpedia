-- Prove2me | solution 1 for GroundTheory.PAdicHodge.coe_padicAlgCl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:01:26.704862+00:00
-- url     : https://prove2.me/submissions/d7dc29c5-acdc-4c1a-8ec6-012d37c5c5e3

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite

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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x : PadicAlgCl p) :
    ((x : PadicAlgCl p) : ℂ_[p]) = algebraMap (PadicAlgCl p) ℂ_[p] x := rfl
end GroundTheory.PAdicHodge
