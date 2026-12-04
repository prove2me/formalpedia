-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_eq_self_of_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:46.37114+00:00
-- url     : https://prove2.me/submissions/160dbff3-d8d9-459a-b30f-8567be2fd921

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
theorem _root_.solution (g : S →+* R) (f : R →+* R) (ψ : S → S) {y c₀ : S} {t c x : R}
    {n : ℕ} (hc : g c₀ = c) (hu : IsUnit (g c₀ * t)) (hx : t ^ n * x = g y) (hψ : ψ y = c₀ ^ n * y)
    (h : g (ψ^[1] y) = (c ^ 1 * t) ^ n * f^[1] x) : f x = x := by
  rw [hc] at hu
  rw [Function.iterate_one, Function.iterate_one, hψ, map_mul, map_pow, hc, ← hx, pow_one] at h
  refine (hu.pow n).mul_left_cancel ?_
  rw [← h]
  ring
end GroundTheory.PAdicHodge.ACris
