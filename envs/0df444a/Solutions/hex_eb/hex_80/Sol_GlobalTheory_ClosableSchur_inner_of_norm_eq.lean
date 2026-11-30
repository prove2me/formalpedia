-- Prove2me | solution 1 for GlobalTheory.ClosableSchur.inner_of_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:26:55.466845+00:00
-- url     : https://prove2.me/submissions/1c9bcef6-63b2-4f9f-b815-82697f8da0ae

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ClosableSchur
theorem _root_.solution (R : H →L[ℂ] H) (hR : ∀ v, ‖R v‖ = ‖v‖) (v w : H) :
    ⟪R v, R w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have h := (LinearMap.norm_map_iff_inner_map_map R).mp hR
  exact h v w
end GlobalTheory.ClosableSchur
