-- Prove2me | solution 1 for SYK.GaussianChaos.integral_gaussianCouplings_signed_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:25.136897+00:00
-- url     : https://prove2.me/submissions/1649e861-47a5-4a50-911b-5e643fbb99e2

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Theorems.hex_c1.hex_0a.Thm_SYK_GaussianChaos_integral_gaussianCouplings_sign
section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
private theorem integral_gaussianCouplings_perm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι ≃ ι) (F : (ι → ℝ) → E) :
    ∫ g, F (fun i => g (e i)) ∂gaussianCouplings ι =
      ∫ g, F g ∂gaussianCouplings ι := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm)
      (gaussianCouplings ι) (gaussianCouplings ι) := by
    exact measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e.symm
  have heq (g : ι → ℝ) :
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) g =
        (fun i => g (e i)) := by
    funext i
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : ι => ℝ) e.symm g (e i)
    simpa using h
  have h := hmp.integral_comp' F
  simp_rw [heq] at h
  exact h
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι ≃ ι) (c : ι → ℝ) (hc : ∀ i, c i = 1 ∨ c i = -1)
    (F : (ι → ℝ) → E) :
    ∫ g, F (fun i => c i * g (e i)) ∂gaussianCouplings ι =
      ∫ g, F g ∂gaussianCouplings ι := by
  calc
    _ = ∫ g, F (fun i => c i * g i) ∂gaussianCouplings ι :=
      integral_gaussianCouplings_perm e (fun g => F (fun i => c i * g i))
    _ = ∫ g, F g ∂gaussianCouplings ι :=
      integral_gaussianCouplings_sign c hc F
end SYK.GaussianChaos
