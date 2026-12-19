-- Prove2me | Theorems.hex_21.hex_89.Thm_GroundTheory_PAdicHodge_ACris_logTeich_mul_eq_add
-- name    : GroundTheory.PAdicHodge.ACris.logTeich_mul_eq_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:21:54.981806+00:00
-- url     : https://prove2.me/theorems/2189e5d6-3991-5b92-8569-60624724ed03
-- title:
--   ACris: log Teich mul eq add
-- statement:
--   The ACris construction uses the log Teich mul eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L281-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L281-L319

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
set_option maxHeartbeats 3200000

theorem GroundTheory.PAdicHodge.ACris.logTeich_mul_eq_add {x η : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)})
    (hη : PreTilt.untilt η = 1) (hxη : PreTilt.untilt (x * η) - 1 ∈ Ideal.span {(p : 𝒪)}) :
    logTeich (K := ℂ_[p]) hxη = logTeich hx + periodT hη := by sorry
