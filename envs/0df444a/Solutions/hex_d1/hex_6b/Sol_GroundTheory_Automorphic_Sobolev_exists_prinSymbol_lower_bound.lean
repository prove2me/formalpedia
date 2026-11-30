-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_prinSymbol_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:48.296267+00:00
-- url     : https://prove2.me/submissions/e907e8f9-5498-4e3b-9bcf-97f6a4071e44

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_c1.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_prinSymbol_smul
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_Automorphic_Sobolev_continuous_prinSymbol
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_19.hex_68.Thm_GroundTheory_Automorphic_Sobolev_norm_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (hnm : 0 < n ∨ 1 ≤ m) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A a m x₀ ξ ≠ 0) :
    ∃ c > 0, ∀ ξ : EuclideanSpace ℝ (Fin n), c * ‖ξ‖ ^ m ≤ ‖prinSymbol A a m x₀ ξ‖ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hm : 1 ≤ m := hnm.resolve_left (lt_irrefl 0)
    refine ⟨1, one_pos, fun ξ ↦ ?_⟩
    have : ξ = 0 := Subsingleton.elim _ _
    rw [this, norm_zero, zero_pow (by omega), mul_zero]
    exact norm_nonneg _
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hu : ‖ev (⟨0, hn⟩ : Fin n)‖ = 1 := norm_ev _
  have hSne : S.Nonempty := ⟨ev ⟨0, hn⟩, by simp [S, hu]⟩
  obtain ⟨u₀, hu₀S, hmin⟩ := hS.exists_isMinOn hSne
    ((continuous_prinSymbol (A := A) (a := a) (m := m) x₀).norm.continuousOn)
  have hu₀ : u₀ ≠ 0 := by
    intro h
    rw [h] at hu₀S
    simp [S] at hu₀S
  refine ⟨‖prinSymbol A a m x₀ u₀‖, norm_pos_iff.2 (hell u₀ hu₀), fun ξ ↦ ?_⟩
  obtain ⟨u, huS, hξu⟩ : ∃ u ∈ S, ξ = ‖ξ‖ • u := by
    by_cases hξ : ξ = 0
    · exact ⟨ev ⟨0, hn⟩, by simp [S, hu], by simp [hξ]⟩
    · refine ⟨‖ξ‖⁻¹ • ξ, ?_, ?_⟩
      · simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ), one_smul]
  have h1 : ‖prinSymbol A a m x₀ ξ‖ = ‖ξ‖ ^ m * ‖prinSymbol A a m x₀ u‖ := by
    conv_lhs => rw [hξu]
    rw [prinSymbol_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg ξ)]
  rw [h1, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin huS) (by positivity)
end GroundTheory.Automorphic.Sobolev
