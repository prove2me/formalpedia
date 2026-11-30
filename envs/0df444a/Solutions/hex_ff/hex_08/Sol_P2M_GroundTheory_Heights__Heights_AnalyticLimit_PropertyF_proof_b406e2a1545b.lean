-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:33.645489+00:00
-- url     : https://prove2.me/submissions/8c2e972c-cb1b-4645-b48b-bf376908c7d4

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Theorems.hex_b3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839
import Theorems.hex_6f.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5
import Theorems.hex_38.hex_32.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf
import Theorems.hex_06.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c
import Theorems.hex_e0.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace PropertyF
theorem _root_.solution (hL : GluedLocal.Statement) (hA : ArgumentConvergenceC2.Statement) : PropertyF.Statement := by
  intro X _ _ _ D A R ρ Cη η hη C hC hcmp k K hK hKs
  obtain ⟨t₀, ht₀, hcmp⟩ := hcmp
  have hloc : ∀ y₀ ∈ K, ∃ r > 0, TendstoC2On (fun t y => R.glued R.φ ρ η C t ((A.chart k).symm y))
      (fun y => R.φ ((A.chart k).symm y)) (closedBall y₀ r) := by
    intro y₀ hy₀
    obtain ⟨N, J, c, hNo, hx₀, hcJ, hJN, -, hglue⟩ := hL D A R ρ Cη η hη ((A.chart k).symm y₀)
    have hO : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (R.Yo ∩ N)) :=
      (A.chart k).isOpen_inter_preimage_symm (R.isOpen_Yo.inter hNo)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y₀ ⟨(hKs hy₀).1, (hKs hy₀).2, hx₀⟩
    have hLO : closedBall y₀ (r / 2) ⊆ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (R.Yo ∩ N) :=
      (closedBall_subset_ball (by linarith)).trans hball
    refine ⟨r / 2, by positivity, ?_⟩
    let jj : Fin R.n → Fin R.n := fun j => if j ∈ J then j else c
    have hjj : ∀ j, jj j ∈ J := fun j => by
      by_cases h : j ∈ J
      · simp only [jj, h, if_true]
      · simp only [jj, h, if_false]; exact hcJ
    have hdata := fun j => hA D A R ρ Cη η hη C hC (jj j) k (closedBall y₀ (r / 2))
      (isCompact_closedBall _ _)
      (fun y hy => ⟨(hLO hy).1, (hLO hy).2.1, hJN _ (hjj j) (hLO hy).2.2⟩)
    choose Uj hUo hLU hfC hargC hT M hM using hdata
    let U := ((A.chart k).target ∩ (A.chart k).symm ⁻¹' N) ∩ ⋂ j, Uj j
    have hUo' : IsOpen U :=
      ((A.chart k).isOpen_inter_preimage_symm hNo).inter (isOpen_iInter_of_finite hUo)
    have hLU' : closedBall y₀ (r / 2) ⊆ U := fun y hy =>
      ⟨⟨(hLO hy).1, (hLO hy).2.2⟩, Set.mem_iInter.2 fun j => hLU j hy⟩
    have hUj : ∀ j, U ⊆ Uj j := fun j y hy => Set.mem_iInter.1 hy.2 j
    let u : ℝ → Fin R.n → (Fin D → ℂ) → ℝ := fun t j y =>
      if j ∈ J then R.regArg R.φ ρ η C t j ((A.chart k).symm y)
      else R.regArg R.φ ρ η C t c ((A.chart k).symm y) - errorWithLinear C t
    let a : Fin R.n → ℝ → ℝ := fun j t => if j ∈ J then 0 else errorWithLinear C t
    have ha : ∀ j, Tendsto (a j) (𝓝[>] 0) (𝓝 0) := fun j => by
      by_cases h : j ∈ J
      · simp only [a, h, if_true]; exact tendsto_const_nhds
      · simp only [a, h, if_false]; exact logErrorBound_tendsto_zero C
    have hu : ∀ t j, u t j = fun y => R.regArg R.φ ρ η C t (jj j) ((A.chart k).symm y) - a j t := by
      intro t j
      funext y
      by_cases h : j ∈ J
      · simp only [u, jj, a, h, if_true, sub_zero]
      · simp only [u, jj, a, h, if_false]
    have : Nonempty (Fin R.n) := ⟨c⟩
    let Mt : ℝ := ∑ j, |M j|
    have H := RegularizedMaxConvergenceC2.proof (Fin R.n) U (closedBall y₀ (r / 2)) (fun y => R.φ ((A.chart k).symm y)) u
      (errorWithLinear C) (fun t => Mt * (t + errorWithLinear C t)) hUo' hLU' ((hfC c).mono (hUj c)) ?ev
      (logErrorBound_tendsto_zero C) ?conv ?grad ?ratio
    · refine TendstoC2On.congr_open hUo' hLU' ?_ H
      filter_upwards [logErrorBound_eventually_pos C hC, nhdsWithin_le_nhds (Iio_mem_nhds ht₀),
        self_mem_nhdsWithin] with t ht (htt : t < t₀) (ht0 : 0 < t) y hy
      exact hglue C t ht.2.1 (hcmp t ht0 htt) _ hy.1.2
    case ev =>
      filter_upwards [logErrorBound_eventually_pos C hC, eventually_all.2 fun j => hargC j] with t ht hcd
      refine ⟨ht.2.1, fun j => ?_⟩
      rw [hu]
      exact ((hcd j).mono (hUj j)).sub contDiffOn_const
    case conv =>
      intro j
      have e : (fun t => u t j) =
          fun t y => R.regArg R.φ ρ η C t (jj j) ((A.chart k).symm y) - a j t := by
        funext t
        exact hu t j
      rw [e]
      exact (hT j).sub_const (ha j)
    case grad =>
      filter_upwards [logErrorBound_eventually_pos C hC, eventually_all.2 fun j => hM j] with t ht hMj j y hy
      rw [hu t j, fderiv_sub_const]
      have hnn : 0 ≤ t + errorWithLinear C t := by linarith [ht.1, ht.2.1]
      calc _ ≤ M j * (t + errorWithLinear C t) := hMj j y hy
        _ ≤ |M j| * (t + errorWithLinear C t) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ ≤ Mt * (t + errorWithLinear C t) := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
              (Finset.mem_univ j)) hnn
    case ratio =>
      have hK0 : Tendsto (fun t => Mt ^ 2 * (1 / C + 1) ^ 2 * errorWithLinear C t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (logErrorBound_tendsto_zero C).const_mul (Mt ^ 2 * (1 / C + 1) ^ 2)
      refine squeeze_zero' ?_ ?_ hK0
      · filter_upwards [logErrorBound_eventually_pos C hC] with t ht
        exact div_nonneg (sq_nonneg _) ht.2.1.le
      · filter_upwards [logErrorBound_eventually_pos C hC] with t ht
        obtain ⟨ht, hε, hCt⟩ := ht
        rw [div_le_iff₀ hε]
        have h1 : t ≤ 1 / C * errorWithLinear C t := by
          rw [one_div_mul_eq_div, le_div_iff₀ hC]
          linarith
        have h2 : 0 ≤ t + errorWithLinear C t := by linarith
        have h3 : t + errorWithLinear C t ≤ (1 / C + 1) * errorWithLinear C t := by linarith
        calc (Mt * (t + errorWithLinear C t)) ^ 2 = Mt ^ 2 * (t + errorWithLinear C t) ^ 2 := by ring
          _ ≤ Mt ^ 2 * ((1 / C + 1) * errorWithLinear C t) ^ 2 := by gcongr
          _ = Mt ^ 2 * (1 / C + 1) ^ 2 * errorWithLinear C t * errorWithLinear C t := by ring
  choose! r hr hTr using hloc
  obtain ⟨T, hTK, hcov⟩ := hK.elim_nhds_subcover (fun y => closedBall y (r y))
    fun y hy => closedBall_mem_nhds y (hr y hy)
  exact ⟨(tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTK y hy)).1).mono hcov,
    (tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTK y hy)).2.1).mono hcov,
    (tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTK y hy)).2.2).mono hcov⟩
end PropertyF
end GroundTheory.Heights₂.Heights.AnalyticLimit
