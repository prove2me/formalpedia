-- Prove2me | solution 1 for GroundTheory.PAdicHodge.saturation_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:24.712661+00:00
-- url     : https://prove2.me/submissions/842788f9-5f23-4462-9ea2-83f5b6802dd6

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout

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
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}
namespace GroundTheory.PAdicHodge
theorem _root_.solution : saturation N = N ↔ IsTorsionFree R (M ⧸ N) := by
  constructor
  · intro h
    rw [← h]
    infer_instance
  · intro _
    refine le_antisymm ?_ (le_saturation N)
    rintro x ⟨r, hr, hx⟩
    have h1 : r • (N.mkQ x) = r • 0 := by
      rw [smul_zero, ← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    have h2 : N.mkQ x = 0 := smul_right_injective (M ⧸ N) hr h1
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
end GroundTheory.PAdicHodge
