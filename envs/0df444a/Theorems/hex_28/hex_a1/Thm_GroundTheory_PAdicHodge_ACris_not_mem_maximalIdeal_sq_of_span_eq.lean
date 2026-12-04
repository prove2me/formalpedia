-- Prove2me | Theorems.hex_28.hex_a1.Thm_GroundTheory_PAdicHodge_ACris_not_mem_maximalIdeal_sq_of_span_eq
-- name    : GroundTheory.PAdicHodge.ACris.not_mem_maximalIdeal_sq_of_span_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:21:50.15931+00:00
-- url     : https://prove2.me/theorems/28a1eaa9-b042-5224-ba1f-8c5c2cd2f4aa
-- title:
--   ACris: not mem maximal Ideal sq of span eq
-- statement:
--   The ACris construction uses the not mem maximal Ideal sq of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L266-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L266-L277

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
omit hp

theorem GroundTheory.PAdicHodge.ACris.not_mem_maximalIdeal_sq_of_span_eq {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {t : R} (ht : maximalIdeal R = Ideal.span {t}) (ht0 : t ≠ 0) : t ∉ maximalIdeal R ^ 2 := by sorry
