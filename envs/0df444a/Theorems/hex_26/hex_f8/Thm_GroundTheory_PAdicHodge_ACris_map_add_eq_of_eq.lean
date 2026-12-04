-- Prove2me | Theorems.hex_26.hex_f8.Thm_GroundTheory_PAdicHodge_ACris_map_add_eq_of_eq
-- name    : GroundTheory.PAdicHodge.ACris.map_add_eq_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:13:59.161681+00:00
-- url     : https://prove2.me/theorems/26f8fe6c-9ecd-5fee-a7e0-28b70fae298e
-- title:
--   ACris: map add eq of eq
-- statement:
--   The ACris construction uses the map add eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L48-L50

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

theorem GroundTheory.PAdicHodge.ACris.map_add_eq_of_eq (f : R →+* R) {x y : R} (hx : f x = x) (hy : f y = y) :
    f (x + y) = x + y := by sorry
