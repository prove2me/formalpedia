-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianIncrementSmallBalls
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:06:56.393483+00:00
-- url     : https://prove2.me/submissions/97b31dfa-df44-48ca-8f7b-fb46067ef386

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Gaussian.Real
import Theorems.hex_b0.hex_71.Thm_RefractedLevy2010_Bridges_gaussianConvolutionSmallBall

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (v : ℝ≥0) (hv : 0 < v)
    (hLaw : ∀ t : ℝ≥0, ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
       P.map (X.X t) = (μ.prod (gaussianReal 0 (t*v))).map (fun p : ℝ×ℝ => p.1+p.2))
    (δ : ℝ) (hδ : 0 ≤ δ) (x t : ℝ) (ht : 0 < t) :
    Tendsto (fun h : ℝ => P {ω | |(x+X.X (t+h).toNNReal ω)-(x+X.X t.toNNReal ω)| ≤ δ*h})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := 2*δ*(Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  have hK : Tendsto (fun h : ℝ => ENNReal.ofReal (K*Real.sqrt h))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hd : Continuous (fun h : ℝ => ENNReal.ofReal (K*Real.sqrt h)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  let s := t.toNNReal
  let u := (t+h).toNNReal
  have hsu : s ≤ u := Real.toNNReal_mono (by linarith)
  have hlen : u-s = h.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hsu]
    change ((t+h).toNNReal : ℝ) - (t.toNNReal : ℝ) = (h.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by linarith),Real.coe_toNNReal _ ht.le,Real.coe_toNNReal _ hpos.le,
      add_sub_cancel_left]
  obtain ⟨μ,hμ,hμeq⟩ := hLaw h.toNNReal
  letI := hμ
  have hEq := (X.stationaryIncrements s u hsu).measure_mem_eq
    (show MeasurableSet {y : ℝ | |y| ≤ δ*h} from measurableSet_le measurable_id.abs measurable_const)
  have hevt : {ω | |(x+X.X u ω)-(x+X.X s ω)| ≤ δ*h} =
      (fun ω => X.X u ω-X.X s ω) ⁻¹' {y : ℝ | |y| ≤ δ*h} := by
    ext ω
    change |(x+X.X u ω)-(x+X.X s ω)| ≤ δ*h ↔ |X.X u ω-X.X s ω| ≤ δ*h
    rw [add_sub_add_left_eq_sub]
  have hmEq : (P.map (X.X h.toNNReal)) {y | |y| ≤ δ*h} =
      P (X.X h.toNNReal ⁻¹' {y | |y| ≤ δ*h}) :=
    Measure.map_apply ((X.adapted h.toNNReal).mono (𝓕.le _) le_rfl)
      (measurableSet_le measurable_id.abs measurable_const)
  rw [hevt,hEq,hlen,← hmEq,hμeq]
  refine (RefractedLevy2010.Bridges.gaussianConvolutionSmallBall μ (h.toNNReal*v)
    (mul_pos (Real.toNNReal_pos.mpr hpos) hv) (δ*h) (mul_nonneg hδ hpos.le)).trans_eq ?_
  congr 1
  have hsqrt : Real.sqrt (2*Real.pi*((h.toNNReal*v : ℝ≥0) : ℝ)) =
      Real.sqrt h * Real.sqrt (2*Real.pi*(v : ℝ)) := by
    rw [NNReal.coe_mul,Real.coe_toNNReal h hpos.le,show 2*Real.pi*(h*(v : ℝ)) =
      h*(2*Real.pi*(v : ℝ)) by ring,Real.sqrt_mul hpos.le]
  rw [hsqrt,mul_inv_rev]
  have hnon : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hc : h * (Real.sqrt h)⁻¹ = Real.sqrt h := by
    field_simp [hnon]
    nlinarith [Real.sq_sqrt hpos.le]
  dsimp [K]
  calc
    2*(δ*h)*((Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*(Real.sqrt h)⁻¹) =
        2*δ*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*(h*(Real.sqrt h)⁻¹) := by ring
    _ = _ := by rw [hc]
