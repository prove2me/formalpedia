-- Prove2me | solution 1 for LoeffenRenaud2010.lemma41
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:31:29.653621+00:00
-- url     : https://prove2.me/submissions/c5850341-6ca2-40c1-a50a-0d629f613023

import Theorems.hex_cf.hex_c9.Thm_LoeffenRenaud2010_Bridges_actual_affine_barrier_coefficient_upper_semicontinuous
import Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
import Theorems.hex_fb.hex_10.Thm_LoeffenRenaud2010_Bridges_actual_avram_fixed_width_scale_ratios
import Theorems.hex_d6.hex_a0.Thm_LoeffenRenaud2010_Bridges_scale_tilt_of_exit_ratio_bound
import Theorems.hex_72.hex_39.Thm_LoeffenRenaud2010_Bridges_scale_diverges_from_monotone_tilt
import Theorems.hex_ad.hex_26.Thm_LoeffenRenaud2010_Bridges_scale_log_derivative_from_exit_ratio
import Theorems.hex_4d.hex_0a.Thm_LoeffenRenaud2010_Bridges_actual_uncontrolled_survival_scale_limit
import Theorems.hex_e5.hex_e9.Thm_LoeffenRenaud2010_Bridges_integrated_scale_tail_ratio
import Theorems.hex_51.hex_d0.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_limit_from_scale_ratios
import Theorems.hex_c6.hex_0c.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_deficit_limit
import Theorems.hex_7e.hex_95.Thm_LoeffenRenaud2010_Bridges_actual_avram_appendix_deficit_formula
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Theorems.hex_a4.hex_3e.Thm_LoeffenRenaud2010_Bridges_corrected_barrier_primitive_limit
import Theorems.hex_f4.hex_5d.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_not_eventually_increasing
import Theorems.hex_a4.hex_3a.Thm_LoeffenRenaud2010_Bridges_barrier_maximum_upper_semicontinuous
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_9d.hex_f6.Thm_AvramDividend_Classical_positive_ratio_order_log_concave_of_differentiable
import Theorems.hex_30.hex_8e.Thm_AvramDividend_Classical_scale_deriv_pos_of_normalized_monotone
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    (∀ R > (0 : ℝ), ¬ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi R)) ∧
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) := by
  let m := LoeffenRenaud2010.meanRate X
  let F := LoeffenRenaud2010.F W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let H := LoeffenRenaud2010.base W q m S K
  let I := LoeffenRenaud2010.integratedScale W
  obtain ⟨φ,hφ,hr⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root X hX q hq hmean
  let L : ℝ := (0-(K*(0-m+q*φ⁻¹)+S*q))/φ
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  obtain ⟨hp,hR⟩ := LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios X q φ hq hφ hr hc hz W hW
  have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hlog := AvramDividend.Classical.positive_ratio_order_log_concave_of_differentiable W hp
    (fun x hx => ((hdiff x hx).hasDerivAt.log (hp x hx).ne').differentiableAt)
    (fun x y t hx hxy ht => (hR t ht).1 hx (hx.trans_le hxy) hxy)
  have hD := LoeffenRenaud2010.Bridges.scale_log_derivative_from_exit_ratio W φ hp hdiff hlog
    (by simpa using (hR 1 (by norm_num)).2.2)
  have hnorm := LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound W φ hp
    (fun x t hx ht => by simpa only [neg_mul] using (hR t ht).2.1 x hx)
  have hwlim := LoeffenRenaud2010.Bridges.scale_diverges_from_monotone_tilt W φ hφ (hp 1 (by norm_num)) hnorm
  have hDpos := AvramDividend.Classical.scale_deriv_pos_of_normalized_monotone W φ hφ hp hnorm hdiff
  have hZ := LoeffenRenaud2010.Bridges.actual_uncontrolled_survival_scale_limit X q φ hq hφ hr W hW
  have hilim := LoeffenRenaud2010.Bridges.integrated_scale_tail_ratio W I q φ hq.ne' hφ.ne' hwlim hZ
  have hF := LoeffenRenaud2010.Bridges.barrier_coefficient_limit_from_scale_ratios W q m S K φ hφ hwlim hD hilim
  obtain ⟨hI,hΔ⟩ := LoeffenRenaud2010.Bridges.actual_avram_no_dividend_deficit_limit X q hq hmean
  have hδ := hΔ.congr' ((eventually_ge_atTop (0 : ℝ)).mono (fun x hx =>
    LoeffenRenaud2010.Bridges.actual_avram_appendix_deficit_formula X q φ hq hφ hr W hW hmean x hx (hI x hx)))
  obtain ⟨hExpand,hDer⟩ := LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hW.2.2.1
  have hU := LoeffenRenaud2010.Bridges.corrected_barrier_primitive_limit W q m S K φ hφ.ne' hδ hZ hExpand
  have hUd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => H y + L*W y) (A x + L*deriv W x) x :=
    (hDer x hx).add ((hdiff x hx).hasDerivAt.const_mul L)
  have hFrac (x : ℝ) (hx : 0 < x) : F x = (1-A x)/(deriv W x) := by
    simp [F,A,LoeffenRenaud2010.F,scaleDeriv,divE,hx.ne']
  obtain ⟨hCross,hNo⟩ := LoeffenRenaud2010.Bridges.barrier_coefficient_not_eventually_increasing
    F (fun y => H y+L*W y) (deriv W) A L 0 hF hU hUd hDpos hFrac
  have husc := LoeffenRenaud2010.Bridges.actual_affine_barrier_coefficient_upper_semicontinuous
    X q φ hq hφ hr hc hz W hW hreg hp hDpos hlog hnorm m S K hK1
  obtain ⟨x,hx,hxL⟩ := hCross 1 (by norm_num)
  exact ⟨hNo,LoeffenRenaud2010.Bridges.barrier_maximum_upper_semicontinuous F L husc hF
    ⟨x,by linarith,hxL⟩⟩
