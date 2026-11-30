-- Prove2me | solution 1 for GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:15.932393+00:00
-- url     : https://prove2.me/submissions/4256bb20-9d3e-4efa-9874-9bf61907ebc9

import Mathlib
import Definitions.hex_de.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPiecewiseConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) {ι : Type} [Countable ι] (S : ι → Set X),
    (∀ k, MeasurableSet (S k)) → Pairwise (Function.onFun Disjoint S) → (∀ x, ∃ k, x ∈ S k) → (∀ k, μ (S k) = 1) →
    ∀ (g : ι → ℂ), Summable (fun k => ‖g k‖) → ∀ f : X → ℂ, (∀ k, ∀ x ∈ S k, f x = g k) →
    ∫ x, f x ∂μ = ∑' k, g k := by
  intro X _ μ ι _ S hS hd hcov hμ g hg f hf
  have hU : (⋃ k, S k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact hcov x
  have hreal : ∀ k, μ.real (S k) = 1 := fun k => by simp [Measure.real, hμ k]
  have hint : ∀ k, IntegrableOn f (S k) μ := fun k =>
    (integrableOn_const (by simp [hμ k])).congr_fun (fun x hx => (hf k x hx).symm) (hS k)
  have hval : ∀ k, ∫ x in S k, f x ∂μ = g k := fun k => by
    rw [setIntegral_congr_fun (hS k) (fun x hx => hf k x hx), setIntegral_const, hreal k, one_smul]
  have hnorm : ∀ k, ∫ x in S k, ‖f x‖ ∂μ = ‖g k‖ := fun k => by
    rw [setIntegral_congr_fun (hS k) (g := fun _ => ‖g k‖) (fun x hx => by simp only [hf k x hx]), setIntegral_const,
      hreal k, one_smul]
  have hI : IntegrableOn f (⋃ k, S k) μ :=
    integrableOn_iUnion_of_summable_integral_norm hint (by simpa only [hnorm] using hg)
  rw [← setIntegral_univ, ← hU, integral_iUnion hS hd hI]
  exact tsum_congr hval
end GlobalTheory
