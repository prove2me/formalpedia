-- Prove2me | solution 1 for GroundTheory.PAdicHodge.IsAdicSum.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:46.198115+00:00
-- url     : https://prove2.me/submissions/bc508c8a-3a5e-4901-abe1-a04efead0033

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog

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
variable {R : Type*} [CommRing R] (I : Ideal R)
variable {I}
namespace GroundTheory.PAdicHodge
namespace IsAdicSum
theorem _root_.solution (c : R) {a : ℕ → R} {s : R} (hs : IsAdicSum I a s) :
    IsAdicSum I (fun n => c * a n) (c * s) := fun k => by
  obtain ⟨N, hN⟩ := hs k
  refine ⟨N, fun M hM => ?_⟩
  rw [← Finset.mul_sum, ← mul_sub]
  exact Ideal.mul_mem_left _ c (hN M hM)
end IsAdicSum
end GroundTheory.PAdicHodge
