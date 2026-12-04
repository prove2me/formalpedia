-- Prove2me | Theorems.hex_33.hex_a8.Thm_GroundTheory_PAdicHodge_ACris_map_mul_eq_of_eq
-- name    : GroundTheory.PAdicHodge.ACris.map_mul_eq_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:13:56.34705+00:00
-- url     : https://prove2.me/theorems/33a8ef36-8278-59c6-a97c-2ed5d4e4ffa6
-- title:
--   ACris: map mul eq of eq
-- statement:
--   The ACris construction uses the map mul eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L52-L53

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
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
open GroundTheory.PAdicHodge.ACris
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]

theorem GroundTheory.PAdicHodge.ACris.map_mul_eq_of_eq (f : R →+* R) {a x : R} (ha : f a = a) (hx : f x = x) : f (a * x) = a * x := by sorry
