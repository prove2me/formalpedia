-- Prove2me | solution 1 for Auto.aux_reduction_hzero_sum_integral_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:45.815832+00:00
-- url     : https://prove2.me/submissions/97a3c8b2-84a8-4451-ae42-92f42bb9ebb5

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_90.hex_06.Thm_Auto_aux_reduction_hzero_integrand_integrable
public import Theorems.hex_16.hex_cb.Thm_Auto_aux_reduction_hzero_integrand_integral_slots

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    (∫ p : ℝ, ∑ q ∈ D.triples,
      aux_reduction_hzero_integrand D q j w0 w1 p) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
  rw [MeasureTheory.integral_finsetSum]
  · calc
      (∑ q ∈ D.triples, ∫ p : ℝ,
        aux_reduction_hzero_integrand D q j w0 w1 p) ≤
          ∑ q ∈ D.triples, (2 : ℝ) ^ (9 : ℕ) *
            ∑ slot : Fin 8,
              aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact aux_reduction_hzero_integrand_integral_slots D q j w0 w1
      _ = (2 : ℝ) ^ (9 : ℕ) *
          ∑ q ∈ D.triples, ∑ slot : Fin 8,
            aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
        rw [Finset.mul_sum]
  · intro q _
    exact aux_reduction_hzero_integrand_integrable D q j w0 w1
end Auto
