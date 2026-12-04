-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.eq_map_of_map_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:20:05.801556+00:00
-- url     : https://prove2.me/submissions/d7f66e8b-f221-4964-97c1-6219c5b6fd25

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
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (g : S →+* R) {y a t₀ : S} {x : R} {n : ℕ}
    (ht : IsUnit (g t₀)) (hy : g y = g t₀ ^ n * x) (hq : y = a * t₀ ^ n) : x = g a :=
  (ht.pow n).mul_left_cancel (by rw [← hy, hq, map_mul, map_pow, mul_comm])
end GroundTheory.PAdicHodge.ACris
