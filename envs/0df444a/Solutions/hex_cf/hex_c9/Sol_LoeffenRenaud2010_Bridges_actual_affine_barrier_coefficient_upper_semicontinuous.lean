-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_barrier_coefficient_upper_semicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:34:02.264814+00:00
-- url     : https://prove2.me/submissions/278db0d2-80f2-41bc-8cd8-3f626d07a564

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Theorems.hex_29.hex_96.Thm_LoeffenRenaud2010_Bridges_right_liminf_quotient_upper_semicontinuous
import Theorems.hex_ef.hex_d9.Thm_LoeffenRenaud2010_Bridges_log_concave_scale_tangent_bound
import Theorems.hex_31.hex_ce.Thm_LoeffenRenaud2010_Bridges_positive_slope_at_origin_from_laplace
import Theorems.hex_f1.hex_4a.Thm_LoeffenRenaud2010_Bridges_log_concave_slope_limit_at_positive_origin
import Theorems.hex_5a.hex_de.Thm_LoeffenRenaud2010_Bridges_avram_psi_quadratic_upper
import Theorems.hex_da.hex_5f.Thm_LoeffenRenaud2010_Bridges_avram_scale_as_chapter_eight
import Theorems.hex_58.hex_b1.Thm_AvramDividend_Classical_scale_deriv_zero_pos_of_normalized_monotone_and_W0
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hc : ConvexOn ℝ (Ici 0) X.ψ) (hz : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hp : ∀ a > 0, 0 < W a) (hDpos : ∀ a > 0, 0 < deriv W a)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x)*W x) (Ioi 0))
    (m S K : ℝ) (hK : K ≤ 1) :
    UpperSemicontinuousOn (LoeffenRenaud2010.F W q m S K) (Ici 0) := by
  let D := derivZeroPlus W
  let N := fun x => 1 - LoeffenRenaud2010.A W q m S K x
  have hcW := hW.2.2.1
  have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hI : ContinuousOn (LoeffenRenaud2010.integratedScale W) (Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hpos : (0 : ℝ) ≤ x+1 := by linarith
    have hWI : IntegrableOn W (Icc 0 (x+1)) :=
      (hcW.mono Icc_subset_Ici_self).integrableOn_Icc
    have hI' : ContinuousOn (LoeffenRenaud2010.integratedScale W) (Icc 0 (x+1)) := by
      change ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, W t) (Icc 0 (x+1))
      simpa only [uIcc_of_le hpos, LoeffenRenaud2010.integratedScale] using
        (intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := x+1)
          (by simpa only [uIcc_of_le hpos] using hWI))
    have hj : Iio (x+1) ∈ 𝓝[Ici (0 : ℝ)] x := nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one x))
    change Tendsto _ (𝓝[Ici (0 : ℝ)] x) _
    rw [← nhdsWithin_inter_of_mem hj]
    exact (hI' x ⟨hx0,by linarith⟩).mono (fun a ha => ⟨ha.2,ha.1.le⟩)
  have hN : ContinuousOn N (Ici 0) := by
    dsimp [N,LoeffenRenaud2010.A]
    exact continuousOn_const.sub ((((continuousOn_const.sub (hcW.const_mul m)).add
      (hI.const_mul q)).const_mul K).add (hcW.const_mul (S*q)))
  have hN0 : ContinuousWithinAt N (Ici 0) 0 := hN 0 (mem_Ici.mpr le_rfl)
  have hw0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) := (hcW 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have hOrigin : UpperSemicontinuousWithinAt (LoeffenRenaud2010.F W q m S K) (Ici 0) 0 := by
    have H (hD : 0 < D) (h' : 0 ≤ N 0 ∨
        Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 D)) :=
      LoeffenRenaud2010.Bridges.right_liminf_quotient_upper_semicontinuous N (deriv W) hN0 hD h'
    suffices h : 0 < D ∧ (0 ≤ N 0 ∨
        Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 D)) by
      change UpperSemicontinuousWithinAt
        (fun x => divE (N x) (if x = 0 then D else ((deriv W x : ℝ) : EReal))) (Ici 0) 0
      exact H h.1 h.2
    by_cases hw : W 0 = 0
    · obtain ⟨C,hC,hψ⟩ := LoeffenRenaud2010.Bridges.avram_psi_quadratic_upper X
      obtain ⟨hQ,hPhi⟩ := LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight X q φ hq hφ hr hc hz W hW
      have hLap (θ : ℝ) (hθ : θ ≥ max 1 (φ+1)) :
          IntegrableOn (fun y => Real.exp (-(θ*y))*W y) (Ioi 0) ∧
          (C*θ^2)⁻¹ ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-(θ*y))*W y := by
        have hθ1 : 1 ≤ θ := (le_max_left _ _).trans hθ
        have hφθ : φ < θ := by linarith [(le_max_right (1 : ℝ) (φ+1)).trans hθ]
        obtain ⟨hi,hI⟩ := hQ.2.2.2.2.2 θ (by linarith) (by rwa [hPhi])
        have hConv := hc.secant_mono_aux2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
          (show θ ∈ Ici 0 from mem_Ici.mpr (by linarith)) hφ hφθ
        have hψpos : 0 < X.ψ θ - q := by
          rw [hz,hr.1.2] at hConv
          simp only [sub_zero] at hConv
          have H' := (le_div_iff₀ (show 0 < θ by linarith)).1 hConv
          have H'' : q < (q / φ)*θ := by
            calc
              q = (q/φ)*φ := (div_mul_cancel₀ _ hφ.ne').symm
              _ < _ := mul_lt_mul_of_pos_left hφθ (div_pos hq hφ)
          linarith
        refine ⟨by simpa only [neg_mul] using hi,?_⟩
        rw [show (∫ y in Ioi (0:ℝ), Real.exp (-(θ*y))*W y) = (X.ψ θ-q)⁻¹ by simpa only [neg_mul] using hI]
        exact inv_anti₀ hψpos (by linarith [hψ θ hθ1])
      obtain ⟨ε,hε,hδ⟩ := LoeffenRenaud2010.Bridges.positive_slope_at_origin_from_laplace W
        (deriv W) C (max 1 (φ+1)) hC (le_max_left _ _) (by simpa only [hw] using hw0) hp
        (fun a ha y hy => LoeffenRenaud2010.Bridges.log_concave_scale_tangent_bound W hp hW.2.2.2.1
          hlog a ha (hd a ha) (hDpos a ha).le y hy.le) hLap
      have hl : (ε : EReal) ≤ D := le_liminf_of_le (h := hδ.mono (fun _ hx => EReal.coe_le_coe_iff.mpr hx))
      exact ⟨(EReal.coe_pos.mpr hε).trans_le hl, Or.inl (by simp [N,LoeffenRenaud2010.A,
        LoeffenRenaud2010.integratedScale,hw,sub_nonneg.mpr hK])⟩
    · have hpos := lt_of_le_of_ne (hW.2.1 0 le_rfl) (Ne.symm hw)
      exact ⟨AvramDividend.Classical.scale_deriv_zero_pos_of_normalized_monotone_and_W0
        W φ hφ hpos hW.2.2.2.1 hmon hd, Or.inr
          (LoeffenRenaud2010.Bridges.log_concave_slope_limit_at_positive_origin W hpos hw0 hp hd hlog)⟩
  intro x hx
  by_cases hx0 : x = 0
  · simpa only [hx0] using hOrigin
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hCder : ContinuousOn (deriv W) (Ioi 0) := by
    have J := hreg.continuousOn_derivWithin (uniqueDiffOn_Ioi (0 : ℝ)) (by norm_num)
    exact J.congr (fun z hz' => (derivWithin_of_mem_nhds (Ioi_mem_nhds (mem_Ioi.mp hz'))).symm)
  have hCden := (hCder x hxp).continuousAt (Ioi_mem_nhds hxp)
  have hFrac := (hN x hx).div hCden.continuousWithinAt (hDpos x hxp).ne'
  apply ContinuousWithinAt.upperSemicontinuousWithinAt
  refine hFrac.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxp)] with y hy
    have hy' : 0 < y := hy
    simp [N,LoeffenRenaud2010.F,scaleDeriv,divE,hy'.ne']
  · simp [N,LoeffenRenaud2010.F,scaleDeriv,divE,hx0]
