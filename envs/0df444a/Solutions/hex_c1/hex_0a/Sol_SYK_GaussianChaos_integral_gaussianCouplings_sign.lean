-- Prove2me | solution 1 for SYK.GaussianChaos.integral_gaussianCouplings_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:27.336326+00:00
-- url     : https://prove2.me/submissions/2c17b86e-7535-43ec-ad27-4c792879c13a

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ι → ℝ)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (F : (ι → ℝ) → E) :
    ∫ g, F (fun i => c i * g i) ∂gaussianCouplings ι = ∫ g, F g ∂gaussianCouplings ι := by
  have hsq : ∀ i, c i * c i = 1 := fun i => by rcases hc i with h | h <;> simp [h]
  let e1 : ∀ i, ℝ ≃ᵐ ℝ := fun i =>
    { toFun := fun x => c i * x
      invFun := fun x => c i * x
      left_inv := fun x => by simp only [← mul_assoc, hsq, one_mul]
      right_inv := fun x => by simp only [← mul_assoc, hsq, one_mul]
      measurable_toFun := measurable_const_mul (c i)
      measurable_invFun := measurable_const_mul (c i) }
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight e1
  have hmp : MeasurePreserving e (gaussianCouplings ι) (gaussianCouplings ι) := by
    refine measurePreserving_pi (f := fun i x => c i * x) _ _ fun i => ?_
    rcases hc i with h | h
    · simp only [h, one_mul]
      exact MeasurePreserving.id _
    · simp only [h, neg_one_mul]
      exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact hmp.integral_comp' F
end SYK.GaussianChaos
