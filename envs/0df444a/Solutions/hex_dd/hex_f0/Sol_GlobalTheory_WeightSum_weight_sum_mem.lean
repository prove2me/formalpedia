-- Prove2me | solution 1 for GlobalTheory.WeightSum.weight_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:26.129918+00:00
-- url     : https://prove2.me/submissions/b8418d0a-b589-4f26-ad03-49c19330fa25

import Mathlib
import Definitions.hex_e8.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalarWeightSum
import Theorems.hex_e2.hex_4c.Thm_GlobalTheory_WeightSum_scalar_weight_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSum
namespace GlobalTheory.WeightSum
theorem _root_.solution {E : Type} [AddCommGroup E] [Module ℂ E] (V : Submodule ℂ E) {ι : Type}
    (S : Finset ι) (w : ι → ℤ) (f : ι → E)
    (h : ∀ z : ℂ, ‖z‖ = (1 : ℝ) → ∑ s ∈ S, z ^ w s • f s ∈ V) :
    ∑ s ∈ S, ((w s : ℤ) : ℂ) • f s ∈ V := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have := scalar_weight_sum S w (fun s => φ (f s)) fun z hz => by
    simpa [map_sum] using hφ _ (h z hz)
  simpa [map_sum] using this
end GlobalTheory.WeightSum
