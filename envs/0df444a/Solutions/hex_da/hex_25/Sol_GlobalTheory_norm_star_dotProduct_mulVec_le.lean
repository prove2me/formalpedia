-- Prove2me | solution 1 for GlobalTheory.norm_star_dotProduct_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:08.687693+00:00
-- url     : https://prove2.me/submissions/9a0772fd-5d84-482a-9a08-8626bb80f179

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {n : Type} [Fintype n] (A : Matrix n n ℂ) (u : n → ℂ) :
    ‖star u ⬝ᵥ A *ᵥ u‖ ≤ (∑ i, ∑ j, ‖A i j‖) * ‖u‖ ^ 2 := by
  have key : ∀ i, ‖star (u i) * ∑ j, A i j * u j‖ ≤ ∑ j, ‖A i j‖ * ‖u‖ ^ 2 := by
    intro i
    rw [norm_mul, norm_star]
    calc ‖u i‖ * ‖∑ j, A i j * u j‖ ≤ ‖u‖ * ∑ j, ‖A i j‖ * ‖u‖ := by
          gcongr
          · exact norm_le_pi_norm u i
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul]
            gcongr
            exact norm_le_pi_norm u j
      _ = ∑ j, ‖A i j‖ * ‖u‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  calc ‖star u ⬝ᵥ A *ᵥ u‖ = ‖∑ i, star (u i) * ∑ j, A i j * u j‖ := by
        simp [dotProduct, mulVec]
    _ ≤ ∑ i, ‖star (u i) * ∑ j, A i j * u j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => key i
    _ = (∑ i, ∑ j, ‖A i j‖) * ‖u‖ ^ 2 := by simp [Finset.sum_mul]
end GlobalTheory
