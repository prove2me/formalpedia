-- Prove2me | solution 1 for GroundTheory.PAdicHodge.eq_pow_mul_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:34:15.783848+00:00
-- url     : https://prove2.me/submissions/a30ab957-f4d3-49c5-9352-a4f949595d5b

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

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
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {D : Type*} [CommRing D] (ι : S →+* T) (j : D →+* T)
    (hj : Function.Injective j) {a : D} {t x : S} {τ κ : D} {m : ℕ} (h : j a = ι (t ^ m * x))
    (ht : ι t = j τ) (hx : ι x = j κ) : a = τ ^ m * κ :=
  hj (by rw [h, map_mul, map_pow, ht, hx, map_mul, map_pow])
end GroundTheory.PAdicHodge
