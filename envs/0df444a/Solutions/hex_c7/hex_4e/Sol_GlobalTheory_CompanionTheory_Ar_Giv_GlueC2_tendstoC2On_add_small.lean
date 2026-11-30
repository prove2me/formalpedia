-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.tendstoC2On_add_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:36.312347+00:00
-- url     : https://prove2.me/submissions/7cd46438-4751-4187-bc6f-fb00065a0b8f

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_65.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_tendstoUniformlyOn_add_small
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution {U N : Set E} (hU : IsOpen U) (hN : N ⊆ U) (hNc : IsCompact N)
    {a : ℝ → E → ℝ} {p Q : E → ℝ} {δ : ℝ → ℝ} (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hQ : ContDiffOn ℝ 2 Q U) (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2 (a t) U)
    (h : TendstoC2On a p N) :
    TendstoC2On (fun t z => a t z + δ t * Q z) p N ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ N,
        ‖fderiv ℝ (fun z => a t z + δ t * Q z) z - fderiv ℝ (a t) z‖ ≤ C * |δ t| := by
  have hD1 : ContinuousOn (fderiv ℝ Q) U := hQ.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ Q)) U :=
    (hQ.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M0, hM0⟩ := hNc.exists_bound_of_continuousOn (hQ.continuousOn.mono hN)
  obtain ⟨M1, hM1⟩ := hNc.exists_bound_of_continuousOn (hD1.mono hN)
  obtain ⟨M2, hM2⟩ := hNc.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ Q)) (by exact hD2.mono hN)
  have hdiffQ : ∀ z ∈ U, DifferentiableAt ℝ Q z := fun z hz =>
    (hQ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hdiff2Q : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ Q) z := fun z hz =>
    ((hQ.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h1 : ∀ t, ContDiffOn ℝ 2 (a t) U → ∀ z ∈ U,
      fderiv ℝ (fun z => a t z + δ t * Q z) z = fderiv ℝ (a t) z + δ t • fderiv ℝ Q z := by
    intro t ht z hz
    have hd : DifferentiableAt ℝ (a t) z :=
      (ht.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have := (hd.hasFDerivAt.add ((hdiffQ z hz).hasFDerivAt.const_mul (δ t))).fderiv
    exact this
  have h2 : ∀ t, ContDiffOn ℝ 2 (a t) U → ∀ z ∈ U,
      fderiv ℝ (fderiv ℝ (fun z => a t z + δ t * Q z)) z =
        fderiv ℝ (fderiv ℝ (a t)) z + δ t • fderiv ℝ (fderiv ℝ Q) z := by
    intro t ht z hz
    have hev : fderiv ℝ (fun z => a t z + δ t * Q z) =ᶠ[𝓝 z]
        fun z => fderiv ℝ (a t) z + δ t • fderiv ℝ Q z := by
      filter_upwards [hU.mem_nhds hz] with y hy using h1 t ht y hy
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ (a t)) z :=
      ((ht.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    exact (hd.hasFDerivAt.add ((hdiff2Q z hz).hasFDerivAt.const_smul (δ t))).fderiv
  refine ⟨⟨?_, ?_, ?_⟩, |M1|, ?_⟩
  · have := tendstoUniformlyOn_add_small (q := Q) hM0 hδ h.1
    simpa [smul_eq_mul] using this
  · have := tendstoUniformlyOn_add_small (q := fderiv ℝ Q) hM1 hδ h.2.1
    refine this.congr ?_
    filter_upwards [ha] with t ht z hz
    exact (h1 t ht z (hN hz)).symm
  · have := tendstoUniformlyOn_add_small (q := fderiv ℝ (fderiv ℝ Q)) hM2 hδ h.2.2
    refine this.congr ?_
    filter_upwards [ha] with t ht z hz
    exact (h2 t ht z (hN hz)).symm
  · filter_upwards [ha] with t ht z hz
    rw [h1 t ht z (hN hz), add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM1 z hz).trans (le_abs_self _)) (abs_nonneg _)
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
