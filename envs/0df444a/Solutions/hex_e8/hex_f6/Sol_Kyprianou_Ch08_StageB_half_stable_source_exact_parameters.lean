-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_source_exact_parameters
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:27.36217+00:00
-- url     : https://prove2.me/submissions/5024e617-bb6a-4504-91a4-2ec58f4eebd0

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_0b.hex_13.Thm_Kyprianou_Ch08_StageB_half_stable_difference_zero_root_slope
import Theorems.hex_9c.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_bv_slope
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The half-stable difference's root, right slope and physical
bounded-variation drift are invariant under using an equivalent
Laplace exponent on the nonnegative half-line. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hE : ∀ β : ℝ, 0 ≤ β → ψ β = β - Real.sqrt (2 * β)) :
    Phi ψ 0 = 2 ∧ selectedRightSlope ψ (Phi ψ 0) = 1/2 ∧
      bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1 := by
  let f (β : ℝ) := β - Real.sqrt (2 * β)
  obtain ⟨hF0, ⟨d, hd⟩, hFs⟩ := half_stable_difference_zero_root_slope
  change Phi f 0 = 2 at hF0
  rw [hF0] at hd hFs
  have hfC : Tendsto (fun t : ℝ => (f (2 + t) - f 2) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (selectedRightSlope f 2)) := by
    unfold selectedRightSlope
    exact Classical.epsilon_spec (p := fun a : ℝ =>
      Tendsto (fun t : ℝ => (f (2 + t) - f 2) / t) (𝓝[>] (0 : ℝ)) (𝓝 a)) ⟨d, hd⟩
  rw [hFs] at hfC
  have hRoot : Phi ψ 0 = Phi f 0 := by
    unfold Phi RightRootSet
    congr 1
    ext z
    change (0 ≤ z ∧ ψ z = 0) ↔ (0 ≤ z ∧ f z = 0)
    constructor <;> intro h
    · refine ⟨h.1, ?_⟩
      exact (hE z h.1).symm.trans h.2
    · exact ⟨h.1, (hE z h.1).trans h.2⟩
  have hC : Tendsto (fun t : ℝ => (ψ (2 + t) - ψ 2) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / 2 : ℝ)) := by
    apply hfC.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change (f (2 + t) - f 2) / t = (ψ (2 + t) - ψ 2) / t
    rw [hE _ (by positivity : 0 ≤ 2 + t), hE 2 (by norm_num)]
  have hC' : Tendsto (fun t : ℝ => (ψ (2 + t) - ψ 2) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (selectedRightSlope ψ 2)) := by
    unfold selectedRightSlope
    exact Classical.epsilon_spec (p := fun a : ℝ =>
      Tendsto (fun t : ℝ => (ψ (2 + t) - ψ 2) / t) (𝓝[>] (0 : ℝ)) (𝓝 a)) ⟨1 / 2, hC⟩
  refine ⟨hRoot.trans hF0, ?_, ?_⟩
  · rw [hRoot, hF0]
    exact tendsto_nhds_unique hC' hC
  · have hr := source_result8_6_zero_discount_v3_bv_slope Ω P D ψ hψ hBV
    have ht := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (Real.sqrt 2)
    have ht0 : Tendsto (fun b : ℝ => Real.sqrt (2 * b) / b) atTop (𝓝 0) := by
      simp only [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      change Real.sqrt 2 * (Real.sqrt b)⁻¹ = Real.sqrt (2 * b) / b
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      field_simp [hsb.ne', hb.ne']
      nlinarith [Real.sq_sqrt hb.le]
    have hL : Tendsto (fun b => ψ b / b) atTop (𝓝 (1 : ℝ)) := by
      have hh : Tendsto (fun b => (1 : ℝ) - Real.sqrt (2 * b) / b) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub ht0
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [hE b hb.le, sub_div, div_self hb.ne']
    exact tendsto_nhds_unique hr hL
