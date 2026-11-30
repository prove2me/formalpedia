-- Prove2me | solution 1 for GlobalTheory.T.integral_piecewise_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:41.81713+00:00
-- url     : https://prove2.me/submissions/05bf0e5c-9567-46d6-a32e-9b1451bf0f31

import Mathlib
import Definitions.hex_de.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPiecewiseConstant
import Mathlib
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPiecewiseConstantStatement
import Theorems.hex_c4.hex_6d.Thm_GlobalTheory_integral_eq_tsum_of_const_on_partition_measure_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) {ι : Type} [Countable ι] (S : ι → Set X),
    (∀ k, MeasurableSet (S k)) → Pairwise (Function.onFun Disjoint S) → (∀ x, ∃ k, x ∈ S k) → (∀ k, μ (S k) = 1) →
    ∀ (g : ι → ℂ), Summable (fun k => ‖g k‖) → ∀ f : X → ℂ, (∀ k, ∀ x ∈ S k, f x = g k) →
    ∫ x, f x ∂μ = ∑' k, g k := by
  first | exact @GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one | exact GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one | (intros; apply GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one <;> assumption)
end _root_.GlobalTheory.T
