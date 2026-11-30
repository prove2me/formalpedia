-- Prove2me | solution 1 for GlobalTheory.FrobIdealDeg.comps_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:04:37.185093+00:00
-- url     : https://prove2.me/submissions/9d8f0d39-f9f8-461a-85fe-4c02c0c3d590

import Mathlib
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_b8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBound
import Theorems.hex_86.hex_9e.Thm_GlobalTheory_FrobIdealDeg_comps_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory GlobalTheory.FrobIdealDeg
open PowerSeries
variable {O : Type} [CommRing O] (l : ℕ) (hl : 2 ≤ l) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧)
  (hφ : ∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) =
    if l ∣ m then PowerSeries.coeff (m / l) f else 0)
namespace GlobalTheory.FrobIdealDeg
theorem _root_.solution : comps l hl φ hφ (0 : O⟦X⟧) = 0 := by
  apply comps_eq
  simp
end GlobalTheory.FrobIdealDeg
