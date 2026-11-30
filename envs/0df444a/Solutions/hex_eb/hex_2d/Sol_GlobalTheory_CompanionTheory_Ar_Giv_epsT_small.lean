-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.epsT_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:06:10.611508+00:00
-- url     : https://prove2.me/submissions/b6a843cc-baf1-4671-8bf5-295cdfd99341

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t ≤ a → |epsT C t| ≤ 1 / 2 ∧ C * epsT C t ≤ 1 := by
  have hL : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := by
      first | exact tendsto_inv_nhdsGT_zero | exact tendsto_inv_zero_atTop
    exact (Real.tendsto_log_atTop.comp hinv).congr fun t => by simp [one_div]
  have hq : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he : Tendsto (fun t => epsT C t) (𝓝[>] 0) (𝓝 0) := by
    have h := (hq.comp hL).const_mul C
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp, epsT]
    ring
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), |epsT C t| < 1 / 2 := by
    have h := he.abs
    rw [abs_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), C * epsT C t < 1 := by
    have h := he.const_mul C
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨u, hu, hsub⟩ : ∃ u ∈ Set.Ioi (0:ℝ), Set.Ioc 0 u ⊆ {t | |epsT C t| < 1 / 2 ∧ C * epsT C t < 1} := by
    first | exact mem_nhdsGT_iff_exists_Ioc_subset.mp (ha.and hb) | exact mem_nhdsWithin_Ioi_iff_exists_Ioc_subset.mp (ha.and hb)
  refine ⟨u, hu, fun t ht htu => ?_⟩
  obtain ⟨h1, h2⟩ := hsub ⟨ht, htu⟩
  exact ⟨h1.le, h2.le⟩
end GlobalTheory.CompanionTheory.Ar.Giv
