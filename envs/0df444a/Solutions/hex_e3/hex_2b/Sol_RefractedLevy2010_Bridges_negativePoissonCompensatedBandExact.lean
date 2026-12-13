-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativePoissonCompensatedBandExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:01.852573+00:00
-- url     : https://prove2.me/submissions/552095bb-ebcc-4871-a6f4-a02594cc943d

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale
import Theorems.hex_ce.hex_fb.Thm_ProbabilityTheory_measurable_lintegral_poissonRandomMeasure_prmEvalSigma
import Theorems.hex_d5.hex_8f.Thm_RefractedLevy2010_Bridges_weightedNegativeBandCadlag
import Theorems.hex_fc.hex_d5.Thm_RefractedLevy2010_Bridges_negativeCompensatedPoissonIntegralPathwise

open MeasureTheory ProbabilityTheory Filter Set RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hB' : B ⊆ Ioo (-1:ℝ) 0) (hfin : ν B < ⊤) :
    let m := (volume : Measure ℝ).prod ν
    let F (t : ℝ≥0) := (Ioc (0:ℝ) (t:ℝ) ×ˢ B).indicator (fun z : ℝ × ℝ => z.2)
    ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ t,StronglyMeasurable[prmFiltration K J ν hd.measurable_count hd.measurable_point t] (M t)) ∧
      (∀ t, ∃ hf : MemLp (F t) 2 m, M t =ᵐ[P] compensatedPoissonIntegral hd (hf.toLp (F t))) ∧
      (∀ t ω,M t ω = -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
        - (t:ℝ)*(∫ y in B,y ∂ν)) ∧
      (∀ᵐ ω ∂P,∀ t,ContinuousWithinAt (fun s => M s ω) (Ici t) t) := by
  intro m F
  let N := poissonRandomMeasure K J
  let H (t : ℝ) : Set (ℝ × ℝ) := Ioc 0 t ×ˢ B
  let G (t : ℝ≥0) (z : ℝ × ℝ) := (H t).indicator (fun z => ENNReal.ofReal (-z.2)) z
  let M (t : ℝ≥0) (ω : Ω) := -(∫⁻ z,G t z ∂N ω).toReal - (t:ℝ)*(∫ y in B,y ∂ν)
  have hH (t : ℝ) : MeasurableSet (H t) := measurableSet_Ioc.prod hB
  have hMF (t : ℝ) : m (H t) < ⊤ := volume_prod_Ioc_prod_lt_top hfin
  have hBm : B ⊆ Ioo (-1:ℝ) 1 := hB'.trans (Ioo_subset_Ioo le_rfl zero_le_one)
  have hN : ∀ᵐ ω ∂P,∀ t : ℝ,N ω (H t)<⊤ := by
    have H' : ∀ᵐ ω ∂P, ∀ k : ℕ,N ω (H k)<⊤ :=
      ae_all_iff.mpr fun k => ae_poissonRandomMeasure_apply_lt_top hd (hH k) (hMF k)
    filter_upwards [H'] with ω hw t
    obtain ⟨k,hk⟩ := exists_nat_ge t
    exact (measure_mono (prod_mono (Ioc_subset_Ioc_right hk) Subset.rfl)).trans_lt (hw k)
  have hInt (U : Measure (ℝ × ℝ)) (t : ℝ≥0) (ht : U (H t)<⊤) : Integrable (F t) U := by
    apply (integrable_indicator_iff (hH t)).mpr
    let R := U.restrict (H t)
    haveI : IsFiniteMeasure R := ⟨by rw [Measure.restrict_apply_univ]; exact ht⟩
    apply (integrable_const (1:ℝ)).mono measurable_snd.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hH t) (μ := U)] with z hz
    have hz' := hB' hz.2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
    exact abs_le.mpr ⟨hz'.1.le,hz'.2.le.trans zero_le_one⟩
  have hFM (t : ℝ≥0) : Measurable (F t) := measurable_snd.indicator (hH t)
  have hFneg (t : ℝ≥0) (z : ℝ × ℝ) : F t z ≤ 0 := by
    by_cases hz : z∈H t
    · change (H t).indicator (fun z : ℝ × ℝ => z.2) z ≤ 0
      rw [indicator_of_mem hz]; exact (hB' hz.2).2.le
    · change (H t).indicator (fun z : ℝ × ℝ => z.2) z ≤ 0
      rw [indicator_of_notMem hz]
  have hGm (t : ℝ≥0) : Measurable (G t) := measurable_snd.neg.ennreal_ofReal.indicator (hH t)
  have hFmean (t : ℝ≥0) : (∫ z,F t z ∂m)=(t:ℝ)*(∫ y in B,y ∂ν) := by
    rw [integral_indicator (hH t)]
    change (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B,z.2 ∂volume.prod ν)=_
    rw [← Measure.prod_restrict]
    have hi := (integrable_indicator_iff (hH t)).mp (hInt m t (hMF t))
    change Integrable _ ((volume.prod ν).restrict (Ioc (0:ℝ) t ×ˢ B)) at hi
    rw [← Measure.prod_restrict] at hi
    rw [integral_prod _ hi]
    simp [integral_const, measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal t.2]
  have hE (t : ℝ≥0) (ω : Ω) (hw : N ω (H t)<⊤) :
      M t ω = (∫ z,F t z ∂N ω) - (∫ z,F t z ∂m) := by
    have H' : G t = fun z => ENNReal.ofReal (-F t z) := by
      funext z
      by_cases hz : z∈H t <;> simp [F,G,H,hz]
    dsimp only [M]
    rw [hFmean,H']
    have H := (ofReal_integral_eq_lintegral_ofReal (hInt _ _ hw).neg
      (Eventually.of_forall fun z => neg_nonneg.mpr (hFneg _ _))).symm
    change (∫⁻ z,ENNReal.ofReal (-F t z) ∂N ω) = ENNReal.ofReal (∫ z,-F t z ∂N ω) at H
    rw [H,ENNReal.toReal_ofReal (integral_nonneg fun z => neg_nonneg.mpr (hFneg _ _)),
      integral_neg,neg_neg]
  refine ⟨M,?_,?_,?_,?_⟩
  · intro t
    have hg := measurable_lintegral_poissonRandomMeasure_prmEvalSigma
      (K := K) (X := J) (m := m) (R := H t) (hH t) (hMF t) (hGm t)
      (fun z hz => indicator_of_notMem hz _)
    have hs : H t ⊆ Iic (t:ℝ) ×ˢ (univ : Set ℝ) := prod_mono Ioc_subset_Iic_self (subset_univ _)
    exact ((hg.mono (prmEvalSigma_mono hs) le_rfl).ennreal_toReal.neg.sub_const _).stronglyMeasurable
  · intro t
    have hf : MemLp (F t) 2 m := memLp_two_bandFun hB hBm hfin 0 t
    refine ⟨hf,?_⟩
    have h : M t =ᵐ[P] compensatedPoissonSum K J (F t) m := by
      filter_upwards [hN] with ω hw
      rw [hE t ω (hw t)]
      exact (Bridges.negativeCompensatedPoissonIntegralPathwise K J ω m (F t)
        (hFM t) (hFneg t) (hInt m t (hMF t)) (hInt (N ω) t (hw t))).symm
    exact h.trans (compensatedPoissonIntegral_eq_sum hd (hFM t) (hInt m t (hMF t)) hf).symm
  · intro t ω
    simp only [M,G,H,N,lintegral_indicator (hH t)]
  · filter_upwards [hN] with ω hw
    have hc := (Bridges.weightedNegativeBandCadlag (N ω) B hB (hB'.trans (Ioo_subset_Icc_self))
      hw).1.1
    have hEq (t : ℝ≥0) : M t ω = (∫ z in H t,z.2 ∂N ω) - (t:ℝ)*(∫ y in B,y ∂ν) := by
      rw [hE t ω (hw t),hFmean,integral_indicator (hH t)]
    intro t
    simp_rw [hEq]
    exact ((hc t t.2).comp continuous_subtype_val.continuousWithinAt
      (fun s hs => NNReal.coe_le_coe.mpr hs)).sub (continuous_subtype_val.mul continuous_const).continuousWithinAt
