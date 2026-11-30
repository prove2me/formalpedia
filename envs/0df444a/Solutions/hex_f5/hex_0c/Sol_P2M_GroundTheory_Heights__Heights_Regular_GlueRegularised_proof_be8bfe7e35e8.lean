-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:58:58.101494+00:00
-- url     : https://prove2.me/submissions/02d2f15e-d34a-4dad-afad-4a2f865d6bf4

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Theorems.hex_55.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_glue_eventually_43cc0c3a0247
import Theorems.hex_6b.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_arg_contDiffAt_edf168e4d4b2
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_4b.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_smoothed_local_a8630248a862
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_58.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_transition_63e9fc06e079
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (IsPsh Mollifier molli coordDiv limsupExt regMax)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic)
noncomputable section
open Classical
namespace GroundTheory.Heights₂.Heights.Regular
namespace GlueRegularised
theorem _root_.solution : GlueRegularised.Statement := by
  intro X _ _ _ D A R ρ η Cη K t ε hcut ht hε hball hcmp
  refine ⟨fun i y hy => ?_, fun k x hx w => ?_⟩
  ·
    have hyt : y ∈ (A.chart i).target := hy.1
    have hx₀ : (A.chart i).symm y ∈ (A.chart i).source := (A.chart i).map_target hyt
    have hψ : IsCompatChart A (A.chart i) := fun l => ⟨A.holo l i, A.holo i l⟩
    have hyx : A.chart i ((A.chart i).symm y) = y := (A.chart i).right_inv hyt
    have hloc := R.glue_eventually ρ η hcut hε.le hcmp ((A.chart i).symm y)
    have hG : ContDiffAt ℝ ∞ (fun y' => regMax ε (fun j : {j // (A.chart i).symm y ∈ R.mid j} =>
        R.phReg ρ K t j ((A.chart i).symm y') + 4 * ε * η j ((A.chart i).symm y')) + ε / 2) y := by
      have hr := ((ReciprocityTheory.AnForm.A.regMax_thm {j // (A.chart i).symm y ∈ R.mid j}).1 ε hε).1
      refine (hr.contDiffAt.comp y (contDiffAt_pi.2 fun j => ?_)).add contDiffAt_const
      have := R.arg_contDiffAt ρ η (K := K) (ε := ε) hcut ht hball hψ hx₀ j.2
      rwa [hyx] at this
    refine (hG.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact (((A.chart i).continuousAt_symm hyt).tendsto.eventually hloc).mono fun y' hy' => hy'.2
  ·
    have hψ := R.compat k
    have hxk : x ∈ (R.chart k).source := R.mid_subset_source k hx
    have hzt : R.chart k x ∈ (R.chart k).target := (R.chart k).map_source hxk
    have hqk : ContDiffAt ℝ ∞ (R.q k) (R.chart k x) :=
      (R.q_smooth k).contDiffAt ((R.chart k).open_target.mem_nhds hzt)
    set b : {j // x ∈ R.mid j} → (Fin D → ℂ) → ℝ := fun j y =>
      R.phReg ρ K t j ((R.chart k).symm y) + 4 * ε * η j ((R.chart k).symm y) + R.q k y with hb_def
    have hb : ∀ j, ContDiffAt ℝ ∞ (b j) (R.chart k x) := fun j =>
      (R.arg_contDiffAt ρ η (K := K) (ε := ε) hcut ht hball hψ hxk j.2).add hqk
    have hadd := ((ReciprocityTheory.AnForm.A.regMax_thm {j // x ∈ R.mid j}).1 ε hε).2.2.2.2.2.2.1
    have hgerm : R.chartFun (R.regularised ρ K t ε η) k =ᶠ[𝓝 (R.chart k x)]
        fun y => regMax ε (fun j => b j y) + ε / 2 := by
      have hloc := R.glue_eventually ρ η hcut hε.le hcmp x
      have ht' : Tendsto (R.chart k).symm (𝓝 (R.chart k x)) (𝓝 x) := by
        have := ((R.chart k).continuousAt_symm hzt).tendsto
        rwa [(R.chart k).left_inv hxk] at this
      filter_upwards [ht'.eventually hloc] with y hy
      simp only [PotentialCharts.chartFun]
      rw [hy.2, hb_def, hadd]
      ring
    have hconst : levi (fun y => regMax ε (fun j => b j y) + ε / 2) (R.chart k x) w =
        levi (fun y => regMax ε (fun j => b j y)) (R.chart k x) w := by
      unfold levi
      have : fderiv ℝ (fun y => regMax ε (fun j => b j y) + ε / 2) =
          fderiv ℝ (fun y => regMax ε (fun j => b j y)) := funext fun _ => fderiv_add_const _
      rw [this]
    rw [levi_congr hgerm w, hconst]
    have hzV : R.chart k x ∈ interior {y | ∀ j, ContDiffAt ℝ 2 (b j) y} :=
      mem_interior_iff_mem_nhds.2 (Filter.eventually_all.2 fun j =>
        ((hb j).of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp))
    refine ReciprocityTheory.AnForm.A.regMaxLevi_thm D {j // x ∈ R.mid j} ε _ b isOpen_interior hε
      (fun j y hy => (interior_subset hy j).contDiffWithinAt) _ hzV w _ fun ⟨j, hj⟩ => ?_
    have hxj : x ∈ (R.chart j).source := R.mid_subset_source j hj
    set T := R.chart j ∘ (R.chart k).symm with hT
    have hTa : AnalyticAt ℂ T (R.chart k x) := analyticAt_transition hψ (R.compat j) hxk hxj
    have hTR : ContDiffAt ℝ ∞ T (R.chart k x) := (hTa.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hTz : T (R.chart k x) = R.chart j x := by simp [hT, (R.chart k).left_inv hxk]
    obtain ⟨hS, hSl⟩ := R.smoothed_local ρ K ht j (hball j x (subset_closure hj))
    have hq : ContDiffAt ℝ ∞ (R.q j) (R.chart j x) :=
      (R.q_smooth j).contDiffAt ((R.chart j).open_target.mem_nhds ((R.chart j).map_source hxj))
    rw [← hTz] at hS hSl hq
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hS2 : ContDiffAt ℝ 2 (R.smoothed ρ K t j ∘ T) (R.chart k x) := (hS.comp _ hTR).of_le h2
    have hQ2 : ContDiffAt ℝ 2 (fun y => R.q k y - R.q j (T y)) (R.chart k x) :=
      (hqk.sub (hq.comp _ hTR)).of_le h2
    have hE2 : ContDiffAt ℝ 2 (η j ∘ (R.chart k).symm) (R.chart k x) :=
      (contDiffAt_comp_symm_of_smoothOn hψ (R.isOpen_mid j) (hcut.smooth j) hj hxk).of_le h2
    have hF2 : ContDiffAt ℝ 2 (fun y => (R.smoothed ρ K t j ∘ T) y + 1 * (R.q k y - R.q j (T y)))
        (R.chart k x) := hS2.add (contDiffAt_const.mul hQ2)
    have hbe : b ⟨j, hj⟩ = fun y => ((R.smoothed ρ K t j ∘ T) y + 1 * (R.q k y - R.q j (T y))) +
        4 * ε * (η j ∘ (R.chart k).symm) y := by
      funext y
      simp only [hb_def, RegChartData.phReg, hT, Function.comp_apply]
      ring
    have e1 := levi_add_smul (4 * ε) hF2 hE2 w
    have e2 := levi_add_smul 1 hS2 hQ2 w
    have e3 := levi_comp (φ := R.smoothed ρ K t j) w hTa (hS.of_le h2)

    have e4 : levi (fun y => R.q k y - R.q j (T y)) (R.chart k x) w = 0 := by
      obtain ⟨W, hWo, hxW, G, hG, hGeq⟩ := R.q_th k x x ⟨R.th.mem_U x, hxk⟩
      obtain ⟨W', hWo', hxW', G', hG', hGeq'⟩ := R.q_th j x x ⟨R.th.mem_U x, hxj⟩
      have hO : IsOpen (W ∩ W' ∩ R.th.U x ∩ (R.chart k).source ∩ (R.chart j).source) :=
        (((hWo.inter hWo').inter (R.th.isOpen_U x)).inter (R.chart k).open_source).inter
          (R.chart j).open_source
      have hxO : x ∈ W ∩ W' ∩ R.th.U x ∩ (R.chart k).source ∩ (R.chart j).source :=
        ⟨⟨⟨⟨hxW, hxW'⟩, R.th.mem_U x⟩, hxk⟩, hxj⟩
      have hev1 : ∀ᶠ y in 𝓝 (R.chart k x),
          (R.chart k).symm y ∈ W ∩ W' ∩ R.th.U x ∩ (R.chart k).source ∩ (R.chart j).source :=
        ((R.chart k).continuousAt_symm hzt).preimage_mem_nhds
          (by rw [(R.chart k).left_inv hxk]; exact hO.mem_nhds hxO)
      have hev := hev1.and ((R.chart k).open_target.mem_nhds hzt)
      have hGa := analyticAt_comp_symm_of_holoOn hψ hG hxW hxk
      have hGa' := analyticAt_comp_symm_of_holoOn hψ hG' hxW' hxk
      have hgerm : (fun y => R.q k y - R.q j (T y)) =ᶠ[𝓝 (R.chart k x)]
          fun y => (((G ∘ (R.chart k).symm) - (G' ∘ (R.chart k).symm)) y).re := by
        filter_upwards [hev] with y hy
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hyt⟩ := hy
        have ek := hGeq _ ⟨⟨h1, h3⟩, h4⟩
        have ej := hGeq' _ ⟨⟨h2, h3⟩, h5⟩
        rw [(R.chart k).right_inv hyt] at ek
        simp only [hT, Function.comp_apply, Pi.sub_apply, Complex.sub_re]
        linarith
      rw [levi_congr hgerm w]
      exact levi_re_analytic (hGa.sub hGa') w
    have hl := hcut.levi_ge j k x ⟨hj, hx⟩ w
    have h4 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 4 * ε)
    have h0 := hSl (fderiv ℂ T (R.chart k x) w)
    rw [hbe, e1, e2, e3, e4]
    nlinarith
end GlueRegularised
end GroundTheory.Heights₂.Heights.Regular
