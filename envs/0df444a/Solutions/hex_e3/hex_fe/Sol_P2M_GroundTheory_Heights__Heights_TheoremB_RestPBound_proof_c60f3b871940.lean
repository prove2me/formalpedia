-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_RestPBound_proof_c60f3b871940
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:27:33.355252+00:00
-- url     : https://prove2.me/submissions/a521e547-81da-433d-97bd-b75539588d40

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
import Theorems.hex_41.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace RestPBound
theorem _root_.solution : RestPBound.Statement := by
  intro d vol F Q _
  refine ⟨2 * |vol| * ∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, restCoeffBound d Q τ k, ?_⟩
  intro p φ hp
  have key : ∀ τ : Fin d.f, ∀ k ∈ Icc 2 d.N,
      Summable (restSeries d p φ Q τ k) ∧
        |∑' n : ℕ, restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * (2 * ((p : ℝ) ^ 2)⁻¹) :=
    fun τ k hk => restSeries_tsum_bound d p hp φ Q τ k (mem_Icc.mp hk).1
  refine ⟨fun τ k hk => (key τ k hk).1, ?_⟩
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hsum : |∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, ∑' n : ℕ, restSeries d p φ Q τ k n| ≤
      ∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, restCoeffBound d Q τ k * (2 * ((p : ℝ) ^ 2)⁻¹) :=
    calc |∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, ∑' n : ℕ, restSeries d p φ Q τ k n|
        ≤ ∑ τ : Fin d.f, |∑ k ∈ Icc 2 d.N, ∑' n : ℕ, restSeries d p φ Q τ k n| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, |∑' n : ℕ, restSeries d p φ Q τ k n| :=
          sum_le_sum fun τ _ => abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum fun τ _ => sum_le_sum fun k hk => (key τ k hk).2
  calc |rest₂ d vol p φ Q|
      = Real.log p * |vol| * |∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, ∑' n : ℕ, restSeries d p φ Q τ k n| := by
        unfold rest₂
        rw [abs_mul, abs_mul, abs_of_nonneg hlog]
    _ ≤ Real.log p * |vol| *
          ∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, restCoeffBound d Q τ k * (2 * ((p : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hlog (abs_nonneg _))
    _ = 2 * |vol| * (∑ τ : Fin d.f, ∑ k ∈ Icc 2 d.N, restCoeffBound d Q τ k) * Real.log p /
          (p : ℝ) ^ 2 := by
        simp only [← Finset.sum_mul]
        rw [div_eq_mul_inv]
        ring
end RestPBound
end GroundTheory.Heights₂.Heights.TheoremB
