-- Prove2me | solution 1 for BilateralRegret.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:22:12.496797+00:00
-- url     : https://prove2.me/submissions/b8b4d02e-79b7-458d-98c2-bb5c708af782

import Mathlib
import Definitions.hex_34.hex_b9.Def_BilateralRegret_GFT

open MeasureTheory Filter Topology Set

namespace BilateralRegretLemma2

open BilateralRegret

lemma gft_eq_indicator (p s b : ℝ) :
    GFT p s b = Set.indicator {x : ℝ × ℝ | x.1 ≤ p ∧ p ≤ x.2} (fun x => x.2 - x.1) (s, b) := by
  simp only [GFT, ind, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp

lemma gft_le (p q s b : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    GFT q s b ≤ GFT p s b + (Ioc p q).indicator 1 s + (Ioc (-p) (-q)).indicator 1 (-b) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  simp only [GFT, ind, Set.indicator, Set.mem_Ioc, Pi.one_apply]
  rcases lt_or_ge p s with h1 | h1 <;> rcases lt_or_ge b p with h2 | h2 <;>
    rcases lt_or_ge q s with h3 | h3 <;> rcases lt_or_ge b q with h4 | h4 <;>
    split_ifs <;> first | linarith | (exfalso; simp_all)

lemma gft_comp_measurable {Ω : Type*} [MeasurableSpace Ω] (S B : Ω → ℝ) (hSm : Measurable S)
    (hBm : Measurable B) (p : ℝ) : Measurable (fun ω => GFT p (S ω) (B ω)) := by
  simp_rw [gft_eq_indicator]
  refine (Measurable.indicator (by fun_prop) ?_).comp (hSm.prodMk hBm)
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)

lemma gft_comp_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    Integrable (fun ω => GFT p (S ω) (B ω)) P := by
  refine Integrable.of_bound (C := 1) (gft_comp_measurable S B hSm hBm p).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  obtain ⟨hs0, hs1⟩ := hS ω
  obtain ⟨hb0, hb1⟩ := hB ω
  simp only [GFT, ind, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · simp

lemma tendsto_real_Ioc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (a : ℝ) :
    Tendsto (fun r => P.real (X ⁻¹' Ioc a r)) (𝓝 a) (𝓝 0) := by
  rw [← nhdsLE_sup_nhdsGT, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Ioc_eq_empty (not_lt.2 hr)]
    simp
  · have h := tendsto_measure_biInter_gt (μ := P) (s := fun r => X ⁻¹' Ioc a r) (a := a)
      (fun r _ => (hX measurableSet_Ioc).nullMeasurableSet)
      (fun i j _ hij => preimage_mono (Ioc_subset_Ioc_right hij))
      ⟨a + 1, by linarith, measure_ne_top _ _⟩
    have hempty : (⋂ r > a, X ⁻¹' Ioc a r) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
      by_cases h : a < X ω
      · exact ⟨(a + X ω) / 2, by linarith, fun h' => by linarith [h'.2]⟩
      · exact ⟨a + 1, by linarith, fun h' => h h'.1⟩
    rw [hempty, measure_empty] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, measureReal_def] using this

end BilateralRegretLemma2

open BilateralRegret BilateralRegretLemma2 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1) :
    UpperSemicontinuous (fun p : ℝ => ∫ ω, GFT p (S ω) (B ω) ∂P) ∧
      ∃ pstar ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∫ ω, GFT p (S ω) (B ω) ∂P ≤ ∫ ω, GFT pstar (S ω) (B ω) ∂P := by
  have husc : UpperSemicontinuous (fun p : ℝ => ∫ ω, GFT p (S ω) (B ω) ∂P) := by
    intro p y hy
    have hbound : ∀ q, ∫ ω, GFT q (S ω) (B ω) ∂P ≤ ∫ ω, GFT p (S ω) (B ω) ∂P
        + P.real (S ⁻¹' Ioc p q) + P.real ((fun ω => -B ω) ⁻¹' Ioc (-p) (-q)) := by
      intro q
      have hmS : MeasurableSet (S ⁻¹' Ioc p q) := hSm measurableSet_Ioc
      have hmB : MeasurableSet ((fun ω => -B ω) ⁻¹' Ioc (-p) (-q)) :=
        hBm.neg measurableSet_Ioc
      have i1 : Integrable ((S ⁻¹' Ioc p q).indicator (1 : Ω → ℝ)) P :=
        (integrable_const 1).indicator hmS
      have i2 : Integrable (((fun ω => -B ω) ⁻¹' Ioc (-p) (-q)).indicator (1 : Ω → ℝ)) P :=
        (integrable_const 1).indicator hmB
      have i0 := gft_comp_integrable P S B hSm hBm hS hB p
      calc ∫ ω, GFT q (S ω) (B ω) ∂P
          ≤ ∫ ω, (GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω
              + ((fun ω => -B ω) ⁻¹' Ioc (-p) (-q)).indicator 1 ω) ∂P := by
            refine integral_mono (gft_comp_integrable P S B hSm hBm hS hB q)
              ((i0.add i1).add i2) fun ω => ?_
            have := gft_le p q (S ω) (B ω) (hS ω) (hB ω)
            simpa [Set.indicator] using this
        _ = _ := by
            rw [integral_add (f := fun ω => GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω)
              (i0.add i1) i2, integral_add i0 i1, integral_indicator_one hmS,
              integral_indicator_one hmB]
    have h1 := tendsto_real_Ioc P S hSm p
    have h2 := (tendsto_real_Ioc P (fun ω => -B ω) hBm.neg (-p)).comp
      (continuous_neg.tendsto p)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    have hev := hsum.eventually (gt_mem_nhds (sub_pos.2 hy))
    filter_upwards [hev] with q hq
    have := hbound q
    simp only [Function.comp_def] at hq
    linarith
  refine ⟨husc, ?_⟩
  obtain ⟨a, ha, hmax⟩ := (husc.upperSemicontinuousOn (Icc 0 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) isCompact_Icc
  exact ⟨a, ha, fun p hp => hmax hp⟩
