-- Prove2me | solution 1 for levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:34:52.990747+00:00
-- url     : https://prove2.me/submissions/d2c796cc-b7ca-4d96-9c0c-d58b3fa8f40f

import Mathlib
import Theorems.hex_14.hex_91.Thm_Kyprianou_Ch05_levyRegularCountableHitLimitV1
import Theorems.hex_e0.hex_7e.Thm_Kyprianou_Ch05_levyIrregularCountableHitLimitV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : NNReal),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P)
    (hH1 : ∀ z, H z ≤ 1) (hH0 : 0 < (H 0).toReal) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, x ≠ 0 → |x| < ε →
      3*((H 0).toReal)^2/8 ≤ (H x).toReal → (H 0).toReal/2 ≤ (H x).toReal := by
  have levyTwoCountableHitLawsProhibitIntermediateClusterV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
      (H : ℝ → ℝ≥0∞)
      (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : NNReal),
        if X t w = z then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P)
      (hH1 : H 0 ≤ 1)
      (r : ℕ → ℝ) (hr : ∀ n, r n ≠ 0) (hr0 : Tendsto r atTop (𝓝 0))
      (b c : ℝ) (hc : 0 < c) (hc0 : c < (H 0).toReal)
      (hlim : Tendsto (fun n => (H (r n)).toReal) atTop (𝓝 c))
      (hblim : Tendsto (fun n => (H (-r n)).toReal) atTop (𝓝 b)) : False := by
    have hrn0 : Tendsto (fun n => -r n) atTop (𝓝 0) := by simpa using hr0.neg
    have hrn (n : ℕ) : -r n ≠ 0 := neg_ne_zero.mpr (hr n)
    have hlim' : Tendsto (fun n => (H (-(-r n))).toReal) atTop (𝓝 c) := by
      simpa only [neg_neg] using hlim
    by_cases hp : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {r n} w) = 0} = 1
    · have hb := Kyprianou.Ch05.levyRegularCountableHitLimitV1 P F X hX hF H hH r hr hr0 hp b hblim
      have hbpos : 0 < b := hc.trans (hb.symm ▸ hc0)
      by_cases hn : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {-r n} w) = 0} = 1
      · have hh := Kyprianou.Ch05.levyRegularCountableHitLimitV1 P F X hX hF H hH
          (fun n => -r n) hrn hrn0 hn c hlim'
        exact hc0.ne hh
      · have hh := Kyprianou.Ch05.levyIrregularCountableHitLimitV1 P F X hX hF H hH
          (fun n => -r n) hrn hrn0 hn c b hbpos hblim hlim'
        have h0 : (H 0).toReal ≤ 1 := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) hH1
        exact (not_lt_of_ge h0) (hh.1 ▸ hc0)
    · have hh := Kyprianou.Ch05.levyIrregularCountableHitLimitV1 P F X hX hF H hH
        r hr hr0 hp b c hc hlim hblim
      have hcn := Kyprianou.Ch05.levyRegularCountableHitLimitV1 P F X hX hF H hH
        (fun n => -r n) hrn hrn0 hh.2 c hlim'
      exact hc0.ne hcn
  classical
  by_contra! hn
  let s (n : ℕ) : ℝ := (((n:ℝ)+1))⁻¹
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs0 : Tendsto s atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨N,hN⟩ := exists_nat_ge a
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast (show N ≤ n+1 by omega))
  choose r hr hrsmall hrlo hrhi using fun n => hn (s n) (hs n)
  have hdr : Tendsto r atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero r).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hrsmall n).le) hs0
  let L := 3*((H 0).toReal)^2/8
  let U := (H 0).toReal/2
  obtain ⟨c,hc,f,hf,hcL⟩ := IsCompact.tendsto_subseq (isCompact_Icc (a := L) (b := U))
    (fun n => show (H (r n)).toReal ∈ Icc L U from ⟨hrlo n,(hrhi n).le⟩)
  have hb01 (n : ℕ) : (H (-(r (f n)))).toReal ∈ Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) (hH1 _)
  obtain ⟨b,hb,g,hg,hbL⟩ := IsCompact.tendsto_subseq isCompact_Icc hb01
  have hcp : 0 < c := lt_of_lt_of_le (by dsimp [L]; positivity) hc.1
  have hc0 : c < (H 0).toReal := hc.2.trans_lt (by dsimp [U]; linarith)
  exact levyTwoCountableHitLawsProhibitIntermediateClusterV1 P F X hX hF H hH (hH1 0)
    (r ∘ f ∘ g) (fun n => hr _) ((hdr.comp hf.tendsto_atTop).comp hg.tendsto_atTop)
    b c hcp hc0 (hcL.comp hg.tendsto_atTop) hbL
