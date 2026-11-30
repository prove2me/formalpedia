-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.eichler_tail_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:59.237488+00:00
-- url     : https://prove2.me/submissions/4a5ee3b2-29fb-4ba6-ad4c-7cb269f687f4

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CauchyParallelogramUpperHalfPlaneStatement
import Definitions.hex_16.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLeStatement
import Definitions.hex_a7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZeroStatement
import Definitions.hex_ab.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecay
import Theorems.hex_fb.hex_01.Thm_GlobalTheory_T_integrableOn_vertical_ray_norm_integral_le
import Theorems.hex_0d.hex_59.Thm_GlobalTheory_T_integral_segment_eq_parallelogram_sides
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_T_tendsto_integral_shifted_segment_zero_of_exp_decay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open MeasureTheory Filter Topology Set
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ) (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (hc : 0 < c)
    (hb : ∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) (hτ : 1 ≤ τ.im) :
    (τ - Complex.I) * ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I)) =
      Complex.I * (∫ s in Ioi (0:ℝ), g (Complex.I + s * Complex.I)) -
        Complex.I * (∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)) := by
  have hI : (1:ℝ) ≤ Complex.I.im := by simp
  have i1 := (GlobalTheory.T.integrableOn_vertical_ray_norm_integral_le g K c m Complex.I hg.continuousOn hc hb hI).1
  have i2 := (GlobalTheory.T.integrableOn_vertical_ray_norm_integral_le g K c m τ hg.continuousOn hc hb hτ).1
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 i1 tendsto_id
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 i2 tendsto_id
  have t3 := GlobalTheory.T.tendsto_integral_shifted_segment_zero_of_exp_decay g K c m τ hg.continuousOn hc hb hτ
  have hlim : Tendsto (fun S : ℝ => Complex.I * (∫ s in (0:ℝ)..S, g (Complex.I + s * Complex.I)) -
        Complex.I * (∫ s in (0:ℝ)..S, g (τ + s * Complex.I)) +
        (τ - Complex.I) * ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I) + S * Complex.I)) atTop
      (𝓝 (Complex.I * (∫ s in Ioi (0:ℝ), g (Complex.I + s * Complex.I)) -
        Complex.I * (∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)) + (τ - Complex.I) * 0)) :=
    ((t1.const_mul _).sub (t2.const_mul _)).add (t3.const_mul _)
  rw [mul_zero, add_zero] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_ge_atTop 0] with S hS
  exact GlobalTheory.T.integral_segment_eq_parallelogram_sides g τ S hg (by linarith) hS
end GlobalTheory.HeckeFamilyMatrices
