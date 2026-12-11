-- Prove2me | solution 1 for Mata2024.Bridges.stoppedHeadAveraged
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:00.48702+00:00
-- url     : https://prove2.me/submissions/6234122e-3ec1-4036-bf9d-f78767bc34c3

import Theorems.hex_44.hex_0c.Thm_Mata2024_Bridges_independentExpStopOccupation
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α r C : ℝ) (hα : 0<α) (hr : 0 < r) (hC : 0 ≤ C)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ t,‖F t‖≤C)
    (T : Ω→ℝ≥0∞) (hT : Measurable T) :
    let K (ω : Ω) (s : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < min (T ω) s then Real.exp (-α*t)*F (ω,t.toNNReal) else 0
    (∫ p : Ω×(ℝ×ℝ),K p.1 p.2.1.toNNReal ∂P.prod ((expMeasure r).prod μ)) =
      ∫ ω, ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < T ω then Real.exp (-(α+r)*t)*F (ω,t.toNNReal) else 0 ∂volume ∂P := by
  dsimp only
  let ρ := expMeasure r
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hr
  let K (ω : Ω) (s : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:ℝ≥0∞) < min (T ω) s then Real.exp (-α*t)*F (ω,t.toNNReal) else 0
  let J (p : (Ω×ℝ)×ℝ) :=
    if (p.2.toNNReal:ℝ≥0∞) < min (T p.1.1) (p.1.2.toNNReal:ℝ≥0∞)
    then Real.exp (-α*p.2)*F (p.1.1,p.2.toNNReal) else 0
  have hmJ : Measurable J := Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      ((hT.comp (measurable_fst.comp measurable_fst)).min
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_fst).real_toNNReal)))
    (((measurable_snd.const_mul (-α)).exp).mul
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd.real_toNNReal))) measurable_const
  have hmk : Measurable (fun p : Ω×ℝ => K p.1 p.2.toNNReal) :=
    hmJ.stronglyMeasurable.integral_prod_right'.measurable
  have hK (ω : Ω) (s : ℝ≥0∞) : ‖K ω s‖≤C/α := by
    exact (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hF.comp
      (measurable_const.prodMk measurable_id)) (fun t => hB (ω,t)) (min (T ω) s)).2
  have hJ : Integrable (fun p : Ω×(ℝ×ℝ) => K p.1 p.2.1.toNNReal) (P.prod (ρ.prod μ)) :=
    Integrable.of_bound (hmk.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).aestronglyMeasurable (C/α)
      (Eventually.of_forall (fun p => hK p.1 _))
  change (∫ p : Ω×(ℝ×ℝ),K p.1 p.2.1.toNNReal ∂P.prod (ρ.prod μ)) = _
  rw [integral_prod _ hJ]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hL : Integrable (fun p : ℝ×ℝ => K ω p.1.toNNReal) (ρ.prod μ) :=
    Integrable.of_bound (hmk.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable
      (C/α) (Eventually.of_forall (fun p => hK ω _))
  change (∫ p : ℝ×ℝ,K ω p.1.toNNReal ∂ρ.prod μ) =
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < T ω
      then Real.exp (-(α+r)*t)*F (ω,t.toNNReal) else 0
  rw [integral_prod _ hL]
  simp only [integral_const,probReal_univ,one_smul]
  have E := Mata2024.Bridges.independentExpStopOccupation α r C hα hr hC
    (fun t => F (ω,t)) (hF.comp (measurable_const.prodMk measurable_id)) (fun t => hB (ω,t)) (T ω)
  refine Eq.trans ?_ E
  apply integral_congr_ae
  filter_upwards [(Mata2024.Bridges.exponentialRealSurvival r hr).2] with s hs
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  have hts : ((t.toNNReal:ℝ≥0∞) < (s.toNNReal:ℝ≥0∞)) ↔ t < s := by
    rw [ENNReal.coe_lt_coe]
    exact_mod_cast (show (t.toNNReal:ℝ) < (s.toNNReal:ℝ) ↔ t < s by
      rw [Real.coe_toNNReal _ ht,Real.coe_toNNReal _ hs.le])
  dsimp only [K]
  simp only [lt_min_iff,hts]
