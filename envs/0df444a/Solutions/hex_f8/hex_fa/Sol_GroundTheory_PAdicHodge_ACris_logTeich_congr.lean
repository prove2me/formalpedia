-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.logTeich_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:31:30.779568+00:00
-- url     : https://prove2.me/submissions/b9e8d9ab-8349-45a5-ab4e-0e65eba97f83

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog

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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x y : 𝒪♭} (h : x = y) (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)})
    (hy : PreTilt.untilt y - 1 ∈ Ideal.span {(p : 𝒪)}) : logTeich (K := ℂ_[p]) hx = logTeich hy := by
  subst h; rfl
end GroundTheory.PAdicHodge.ACris
