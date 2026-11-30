-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:52.956913+00:00
-- url     : https://prove2.me/submissions/599ac5d5-0e0d-4276-8df4-f151acc4bd2c

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Theorems.hex_a2.hex_c4.Thm_GlobalTheory_ExpSumUniq_norm_chr
import Theorems.hex_c7.hex_d3.Thm_GlobalTheory_ExpSumUniq_chr_sub
import Theorems.hex_07.hex_34.Thm_GlobalTheory_ExpSumUniq_continuous_chr
import Theorems.hex_8a.hex_e1.Thm_GlobalTheory_ExpSumUniq_tendsto_avg
import Theorems.hex_73.hex_42.Thm_GlobalTheory_ExpSumUniq_rho_prob
import Theorems.hex_5a.hex_96.Thm_GlobalTheory_ExpSumUniq_integral_chr
import Theorems.hex_fd.hex_1e.Thm_GlobalTheory_ExpSumUniq_prod_indicator_zero_eq_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution : ∀ (N : ℕ) (Ξ : Type) (lam : Ξ → Fin N → ℝ) (c : Ξ → ℂ),
    Function.Injective lam → Summable c →
    (∀ t : Fin N → ℝ, ∑' ξ, c ξ * Complex.exp (2 * Real.pi * Complex.I *
      ∑ j, (lam ξ j : ℂ) * (t j : ℂ)) = 0) →
    ∀ ξ, c ξ = 0 := by
  intro N Ξ lam c hinj hc hsum ξ₀
  let g : Ξ → (Fin N → ℝ) → ℂ := fun ξ t => c ξ * chr (lam ξ - lam ξ₀) t
  have hg0 : ∀ t, ∑' ξ, g ξ t = 0 := by
    intro t
    have h : ∑' ξ, c ξ * chr (lam ξ) t = 0 := hsum t
    simp only [g, chr_sub, ← mul_div_assoc]
    rw [tsum_div_const, h, zero_div]
  have hcn : Summable (fun ξ => ‖c ξ‖) := summable_norm_iff.mpr hc
  have hgn : ∀ ξ t, ‖g ξ t‖ = ‖c ξ‖ := by
    intro ξ t; simp [g, norm_mul, norm_chr]
  have hgs : ∀ t, Summable (fun ξ => g ξ t) := fun t =>
    Summable.of_norm (by simpa [hgn] using hcn)
  refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨F, hF, hF0⟩ : ∃ F : Finset Ξ, ∑' ξ : {x // x ∉ F}, ‖c ξ‖ < ε ∧ {ξ₀} ≤ F :=
    (((tendsto_tsum_compl_atTop_zero (fun ξ => ‖c ξ‖)).eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop {ξ₀})).exists
  have hξ₀F : ξ₀ ∈ F := Finset.singleton_subset_iff.mp hF0
  have hbound : ∀ t, ‖∑ ξ ∈ F, g ξ t‖ ≤ ε := by
    intro t
    have h := (hgs t).sum_add_tsum_subtype_compl F
    rw [hg0 t] at h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    have hs : Summable (fun ξ : {x // x ∉ F} => ‖g ξ t‖) := by
      have h' : Summable (fun ξ : {x // x ∉ F} => ‖c ξ‖) :=
        hcn.comp_injective Subtype.val_injective
      simp only [hgn]; exact h'
    calc _ ≤ ∑' ξ : {x // x ∉ F}, ‖g ξ t‖ := norm_tsum_le_tsum_norm hs
      _ = ∑' ξ : {x // x ∉ F}, ‖c ξ‖ := by simp [hgn]
      _ ≤ ε := hF.le
  have hA : ∀ R : ℝ, 0 < R → ‖∑ ξ ∈ F, c ξ * ∏ j, avg R ((lam ξ - lam ξ₀) j)‖ ≤ ε := by
    intro R hR
    haveI := rho_prob hR
    have hint : ∫ t, ∑ ξ ∈ F, g ξ t ∂(Measure.pi fun _ : Fin N => rho R)
        = ∑ ξ ∈ F, c ξ * ∏ j, avg R ((lam ξ - lam ξ₀) j) := by
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        simp only [g]
        rw [integral_const_mul, integral_chr hR]
      · intro ξ _
        exact Integrable.of_bound
          ((continuous_const.mul (continuous_chr _)).aestronglyMeasurable) ‖c ξ‖
          (Eventually.of_forall fun t => (hgn ξ t).le)
    rw [← hint]
    calc _ ≤ ε * (Measure.pi fun _ : Fin N => rho R).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)
      _ = ε := by simp
  have hlim : Tendsto (fun R : ℝ => ∑ ξ ∈ F, c ξ * ∏ j, avg R ((lam ξ - lam ξ₀) j)) atTop
      (𝓝 (c ξ₀)) := by
    have := tendsto_finset_sum F fun ξ _ =>
      (tendsto_finset_prod Finset.univ fun j _ => tendsto_avg ((lam ξ - lam ξ₀) j)).const_mul (c ξ)
    convert this using 2
    simp_rw [prod_indicator_zero_eq_ite]
    rw [Finset.sum_eq_single ξ₀]
    · simp
    · intro ξ _ hξ
      rw [if_neg (sub_ne_zero.mpr (hinj.ne hξ)), mul_zero]
    · intro h; exact absurd hξ₀F h
  exact le_of_tendsto hlim.norm (by
    filter_upwards [eventually_gt_atTop 0] with R hR using hA R hR)
end GlobalTheory.ExpSumUniq
