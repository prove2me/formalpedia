-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.sc_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:28.764799+00:00
-- url     : https://prove2.me/submissions/a69e5c56-52fc-43d7-8998-45e15134b623

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
namespace GlobalTheory.HWL.Disc
theorem _root_.solution {a : K⟦X⟧} (n : ℕ) (h : ∀ k, ‖coeff k a‖ ≤ ((k : ℝ) + 1) ^ n) : SC a := by
  intro r hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one n (r := r) (by rwa [Real.norm_of_nonneg hr0.le])
  have h2 := ((summable_nat_add_iff 1).2 h1).mul_right r⁻¹
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
  have : ((k + 1 : ℕ) : ℝ) ^ n * r ^ (k + 1) * r⁻¹ = ((k : ℝ) + 1) ^ n * r ^ k := by
    push_cast; rw [pow_succ]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (h k) (by positivity)
end GlobalTheory.HWL.Disc
