-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.galois_mem_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:23.376093+00:00
-- url     : https://prove2.me/submissions/4a7e305c-4c41-49e3-a4c2-4cb390c815a4

import Mathlib
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R] (g : R →+* R) {a b β γ T : R}
    (hgb : g b ≠ 0) (hrel : g a * b - a * g b = T * g b * b) (h : β * a = γ * b) :
    g β * a = (g γ - T * g β) * b := by
  have hg := congrArg g h
  rw [map_mul, map_mul] at hg
  refine mul_right_cancel₀ hgb ?_
  linear_combination b * hg - g β * hrel
end GroundTheory.PAdicHodge.WAFrac
