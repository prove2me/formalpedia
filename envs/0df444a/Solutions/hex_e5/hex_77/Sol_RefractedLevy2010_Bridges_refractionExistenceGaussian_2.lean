-- Prove2me | solution 2 for RefractedLevy2010.Bridges.refractionExistenceGaussian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:00:47.841485+00:00
-- url     : https://prove2.me/submissions/ee8fa19e-32ad-4b77-b84a-a1b82170c647

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_7e.hex_8b.Thm_RefractedLevy2010_Bridges_gaussianCharacteristicWitness
import Theorems.hex_70.hex_92.Thm_RefractedLevy2010_Bridges_gaussianCharacteristicAmplitude
import Theorems.hex_3f.hex_0f.Thm_RefractedLevy2010_Bridges_boundedConcentrationCos
import Theorems.hex_ac.hex_ad.Thm_RefractedLevy2010_Bridges_adaptedAvoidanceExistence
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open MeasureTheory ProbabilityTheory Set Filter Complex AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hgaussian : 0 < X.σ)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by
  letI := X.isProbability
  have hUBV : ¬ X.BoundedVariation := fun h => hgaussian.ne' h.1
  obtain ⟨θ,hθ,hψ⟩ := unbounded_psi_discount_denominator_eventually_linear X hUBV 0 le_rfl 1
  have hpos : 0 < X.ψ θ := lt_of_lt_of_le zero_lt_one hθ |>.trans
    (by simpa only [one_mul,add_zero] using hψ θ le_rfl)
  obtain ⟨T,hv,hChar⟩ := RefractedLevy2010.Bridges.gaussianCharacteristicWitness X θ
    (zero_le_one.trans hθ) hpos hgaussian
  apply RefractedLevy2010.Bridges.adaptedAvoidanceExistence X hcomplete δ b x hδ.1.le
  intro hBad
  let ξ : ℝ := 1/(|δ|+1)
  have hξ : 0 < ξ := by unfold ξ; positivity
  let e : ℝ := (T.gaussianVariance : ℝ)*ξ^2/16
  have hep : 0 < e := by
    have hv' : 0 < (T.gaussianVariance : ℝ) := by exact_mod_cast hv
    unfold e
    positivity
  have hp3 : ENNReal.ofReal (3/4 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < e := nhdsWithin_le_nhds (gt_mem_nhds hep)
  have H := (hBad.eventually (lt_mem_nhds hp3)).and (hne.and self_mem_nhdsWithin)
  obtain ⟨t,ht,hTe,ht0⟩ := H.exists
  have htp : 0 < t := ht0
  let Y (ω : Ω) := X.X t.toNNReal ω/t
  have hXm : Measurable (X.X t.toNNReal) := (X.adapted _).mono (𝓕.le _) le_rfl
  have hYm : Measurable Y := hXm.div_const t
  have hYes : ENNReal.ofReal (3/4 : ℝ) < P {ω | |Y ω| ≤ δ} := by
    convert ht using 1
    congr 1
    ext ω
    change (|X.X t.toNNReal ω/t| ≤ δ) ↔ |X.X t.toNNReal ω| ≤ δ*t
    rw [abs_div,abs_of_pos htp,div_le_iff₀ htp]
  have hCos := RefractedLevy2010.Bridges.boundedConcentrationCos P Y hYm δ ξ ⟨hξ.le,le_rfl⟩ hYes
  let a := (t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)
  have hamp := RefractedLevy2010.Bridges.gaussianCharacteristicAmplitude T t htp ξ
  have hAmp : a.re ≤ -8 := by
    have hT8 : (8 : ℝ) ≤ (T.gaussianVariance : ℝ)*ξ^2/(2*t) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) htp)]
      dsimp [e] at hTe
      linarith
    exact hamp.trans (neg_le_neg hT8)
  let G (s : ℝ) := Complex.exp (((ξ/t : ℝ) : ℂ) * (s : ℂ) * I)
  have hG : Continuous G := by unfold G; fun_prop
  have K := hChar t.toNNReal (ξ/t)
  rw [Real.coe_toNNReal _ htp.le,charFun_apply_real] at K
  change (∫ s,G s ∂P.map (X.X t.toNNReal)) = a.exp at K
  rw [integral_map hXm.aemeasurable hG.measurable.aestronglyMeasurable] at K
  have hIntG : Integrable (fun ω => G (X.X t.toNNReal ω)) P :=
    (integrable_const (1 : ℝ)).mono (hG.measurable.comp hXm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simp [G,Complex.norm_exp,Complex.mul_re,Complex.mul_im])
  have hReal : (∫ ω, Real.cos (ξ*Y ω) ∂P) = Real.exp a.re * Real.cos a.im := by
    have hRe : (∫ ω, (G (X.X t.toNNReal ω)).re ∂P) =
        (∫ ω, G (X.X t.toNNReal ω) ∂P).re := integral_re hIntG
    rw [K,Complex.exp_re] at hRe
    rw [← hRe]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    dsimp only [G]
    rw [Complex.exp_re]
    simp [Complex.mul_im,Complex.mul_re,Y]
    apply congrArg Real.cos
    ring
  have hExp : Real.exp a.re ≤ (1/9 : ℝ) := by
    calc
      Real.exp a.re ≤ Real.exp (-8) := Real.exp_le_exp.mpr hAmp
      _ = (Real.exp 8)⁻¹ := Real.exp_neg _
      _ ≤ (1/9 : ℝ) := by
        rw [one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (9 : ℝ))]
        linarith [Real.add_one_le_exp (8 : ℝ)]
  rw [hReal] at hCos
  have hB := mul_le_of_le_one_right (Real.exp_pos a.re).le (Real.cos_le_one a.im)
  linarith
