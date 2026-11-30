-- Prove2me | Theorems.hex_41.hex_b8.Thm_GroundTheory_PAdicHodge_ACris_thetaZero_logTermJ_mem
-- name    : GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:14:07.34105+00:00
-- url     : https://prove2.me/theorems/41b8023d-7331-494b-bce6-4d222fc290f5
-- title:
--   ACris: theta Zero log Term J mem
-- statement:
--   The ACris construction uses the theta Zero log Term J mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L228-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L228-L257

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}

theorem GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_mem {x : AInf K p} (hx : x ∈ pdIdeal K p) {c : 𝒪}
    (hc : θ x = (p : 𝒪) ^ 2 * c) (m : ℕ) :
    thetaZero K p (logTermJ hx (m + 1)) ∈ Ideal.span {(p : 𝒪) ^ 3} := by sorry
