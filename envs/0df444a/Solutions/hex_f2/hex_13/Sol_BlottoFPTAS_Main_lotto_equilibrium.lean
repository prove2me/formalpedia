-- Prove2me | solution 1 for BlottoFPTAS.Main.lotto_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:38:54.8052+00:00
-- url     : https://prove2.me/submissions/83980049-0a70-492e-b429-3d8547d683de

import Mathlib
import Definitions.hex_e7.hex_4c.Def_BlottoFPTAS_Main_Game
import Definitions.hex_2e.hex_08.Def_BlottoFPTAS_Main_Lotto

open MeasureTheory BlottoFPTAS.Main

lemma blotto_share_swap (s t : ℝ) : share t s = 1 - share s t := by
  unfold share
  rcases lt_trichotomy t s with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · subst h; simp; norm_num
  · simp [h, not_lt.mpr h.le, h.ne]

lemma blotto_share_nonneg (s t : ℝ) : 0 ≤ share s t := by
  unfold share; split_ifs <;> norm_num

lemma blotto_share_le_one (s t : ℝ) : share s t ≤ 1 := by
  unfold share; split_ifs <;> norm_num

lemma blotto_measurable_share : Measurable (fun p : ℝ × ℝ => share p.1 p.2) := by
  unfold share
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      measurable_const)

lemma blotto_measurable_share_right (s : ℝ) : Measurable (fun t : ℝ => share s t) :=
  blotto_measurable_share.comp (measurable_const.prodMk measurable_id)

lemma blotto_measurable_payoff {n : ℕ} (w : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => payoff w p.1 p.2) := by
  unfold payoff
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  exact blotto_measurable_share.comp (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

lemma blotto_payoff_abs_le {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (z x : Fin n → ℝ) : |payoff v z x| ≤ 1 := by
  unfold payoff
  rw [abs_le]; constructor
  · have : 0 ≤ ∑ i, v i * share (z i) (x i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (blotto_share_nonneg _ _)
    linarith
  · calc ∑ i, v i * share (z i) (x i) ≤ ∑ i, v i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (blotto_share_le_one _ _) (hv i).le
      _ = 1 := by simp [hsum]

lemma blotto_integrable_share (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun t => share s t) ν := by
  refine Integrable.of_bound (C := 1) (blotto_measurable_share_right s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [blotto_share_nonneg s t], blotto_share_le_one s t⟩

/-- Against `Unif[0, l]`, a bid `s ≥ 0` wins at most `s / l` in expectation. -/
lemma blotto_share_unif (l s : ℝ) (hl : 0 < l) (hs : 0 ≤ s) :
    ∫ t, share s t ∂(unifOn l) ≤ s / l := by
  unfold unifOn
  rw [integral_smul_measure]
  have hm : MeasurableSet (Set.Iic s) := measurableSet_Iic
  have h1 : ∫ t, share s t ∂(volume.restrict (Set.Icc (0 : ℝ) l)) ≤
      ∫ t, (Set.Iic s).indicator (1 : ℝ → ℝ) t ∂(volume.restrict (Set.Icc (0 : ℝ) l)) := by
    refine integral_mono (blotto_integrable_share s _) ((integrable_const 1).indicator hm) ?_
    intro t
    by_cases ht : t ≤ s
    · simp [Set.indicator_of_mem (show t ∈ Set.Iic s from ht), blotto_share_le_one]
    · have : share s t = 0 := by
        unfold share; push Not at ht
        simp [not_lt.mpr ht.le, (ne_of_lt ht)]
      simp [this, Set.indicator_of_notMem (show t ∉ Set.Iic s from ht)]
  rw [integral_indicator_one hm] at h1
  have h2 : (volume.restrict (Set.Icc (0 : ℝ) l)).real (Set.Iic s) ≤ s := by
    rw [measureReal_restrict_apply hm]
    calc volume.real (Set.Iic s ∩ Set.Icc 0 l) ≤ volume.real (Set.Icc 0 s) := by
          refine measureReal_mono (fun t ht => ⟨ht.2.1, ht.1⟩) measure_Icc_lt_top.ne
      _ = s := by simp [Real.volume_real_Icc, hs]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hl.le, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hl.le)

lemma blotto_unifOn_finite (l : ℝ) (hl : 0 < l) : IsFiniteMeasure (unifOn l) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hl).ne')

lemma blotto_share_atomUnif (p l s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 < l) (hs : 0 ≤ s) :
    ∫ t, share s t ∂(atomUnif p l) ≤ (1 - p) + p * (s / l) := by
  have := blotto_unifOn_finite l hl
  have : IsFiniteMeasure (ENNReal.ofReal p • unifOn l) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold atomUnif
  rw [integral_add_measure (blotto_integrable_share s _) (blotto_integrable_share s _),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]
  have h1 := blotto_share_le_one s 0
  have h2 := blotto_share_unif l s hl hs
  nlinarith

/-- Expected payoff of a pure bid depends only on the marginals. -/
lemma blotto_integral_payoff {n : ℕ} (w z : Fin n → ℝ) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] :
    ∫ x, payoff w z x ∂μ = ∑ i, w i * ∫ t, share (z i) t ∂(marginal μ i) := by
  unfold payoff
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    congr 1
    unfold marginal
    rw [integral_map (measurable_pi_apply i).aemeasurable
      (blotto_measurable_share_right _).aestronglyMeasurable]
  · intro i _
    refine Integrable.const_mul ?_ _
    have : IsFiniteMeasure (μ.map fun x => x i) := inferInstance
    exact (blotto_integrable_share (z i) (μ.map fun x => x i)).comp_measurable
      (measurable_pi_apply i)

theorem solution {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (hsum : ∑ i, v i = 1) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (μA μB : Measure (Fin n → ℝ))
    (hA : IsStrategy n 1 μA) (hB : IsStrategy n b μB)
    (hmargA : ∀ i, marginal μA i = unifOn (2 * v i))
    (hmargB : ∀ i, marginal μB i = atomUnif b (2 * v i)) :
    U v μA b ≤ b / 2 ∧ U v μB 1 ≤ 1 - b / 2 ∧ IsEpsNash v b 0 μA μB ∧
      expUA v μA μB = 1 - b / 2 ∧ expUB v μA μB = b / 2 := by
  have := hA.1
  have := hB.1
  -- deviation of B against μA
  have devB : ∀ z ∈ X n b, ∫ x, payoff v z x ∂μA ≤ b / 2 := by
    intro z hz
    rw [blotto_integral_payoff]
    calc ∑ i, v i * ∫ t, share (z i) t ∂(marginal μA i) ≤ ∑ i, z i / 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hmargA]
          have h := blotto_share_unif (2 * v i) (z i) (by linarith [hv i]) (hz.1 i)
          have hvi := hv i
          calc v i * ∫ t, share (z i) t ∂(unifOn (2 * v i)) ≤ v i * (z i / (2 * v i)) :=
                mul_le_mul_of_nonneg_left h hvi.le
            _ = z i / 2 := by field_simp
      _ = (∑ i, z i) / 2 := by rw [Finset.sum_div]
      _ ≤ b / 2 := by linarith [hz.2]
  -- deviation of A against μB
  have devA : ∀ x ∈ X n 1, ∫ y, payoff v x y ∂μB ≤ 1 - b / 2 := by
    intro x hx
    rw [blotto_integral_payoff]
    calc ∑ i, v i * ∫ t, share (x i) t ∂(marginal μB i)
        ≤ ∑ i, (v i * (1 - b) + b * (x i / 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hmargB]
          have hvi := hv i
          have h := blotto_share_atomUnif b (2 * v i) (x i) hb0.le hb1 (by linarith) (hx.1 i)
          calc v i * ∫ t, share (x i) t ∂(atomUnif b (2 * v i))
              ≤ v i * ((1 - b) + b * (x i / (2 * v i))) := mul_le_mul_of_nonneg_left h hvi.le
            _ = v i * (1 - b) + b * (x i / 2) := by field_simp
      _ = (1 - b) * ∑ i, v i + b / 2 * ∑ i, x i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 1 - b / 2 := by rw [hsum]; nlinarith [hx.2]
  have hne : ∀ c : ℝ, 0 ≤ c → Nonempty (X n c) := fun c hc =>
    ⟨⟨0, fun _ => le_refl _, by simpa using hc⟩⟩
  have hUA : U v μA b ≤ b / 2 := by
    have := hne b hb0.le
    exact ciSup_le fun z => devB z.1 z.2
  have hUB : U v μB 1 ≤ 1 - b / 2 := by
    have := hne 1 zero_le_one
    exact ciSup_le fun x => devA x.1 x.2
  -- integrability on the product
  have bnd : ∀ f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, Measurable f → (∀ p, |f p| ≤ 1) →
      Integrable f (μA.prod μB) := fun f hf hb =>
    Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)
  have iA : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => uA v p.1 p.2) (μA.prod μB) :=
    bnd _ (blotto_measurable_payoff v) fun p => blotto_payoff_abs_le v hv hsum _ _
  have iB : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => uB v p.1 p.2) (μA.prod μB) :=
    bnd _ ((blotto_measurable_payoff v).comp measurable_swap)
      fun p => blotto_payoff_abs_le v hv hsum _ _
  have hsumAB : expUA v μA μB + expUB v μA μB = 1 := by
    unfold expUA expUB
    rw [← integral_add iA iB]
    have : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), uA v p.1 p.2 + uB v p.1 p.2 = 1 := by
      intro p
      unfold uA uB payoff
      rw [← Finset.sum_add_distrib, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [blotto_share_swap]; ring
    simp only [this, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have aeA : ∀ᵐ x ∂μA, x ∈ X n 1 := mem_ae_iff.mpr hA.2
  have aeB : ∀ᵐ y ∂μB, y ∈ X n b := mem_ae_iff.mpr hB.2
  have hEA : expUA v μA μB ≤ 1 - b / 2 := by
    unfold expUA
    rw [integral_prod _ iA]
    calc ∫ x, ∫ y, uA v x y ∂μB ∂μA ≤ ∫ _x, (1 - b / 2) ∂μA := by
          refine integral_mono_ae iA.integral_prod_left (integrable_const _) ?_
          filter_upwards [aeA] with x hx using devA x hx
      _ = 1 - b / 2 := by simp
  have hEB : expUB v μA μB ≤ b / 2 := by
    unfold expUB
    rw [integral_prod_symm _ iB]
    calc ∫ y, ∫ x, uB v x y ∂μA ∂μB ≤ ∫ _y, b / 2 ∂μB := by
          refine integral_mono_ae iB.integral_prod_right (integrable_const _) ?_
          filter_upwards [aeB] with y hy using devB y hy
      _ = b / 2 := by simp
  have eA : expUA v μA μB = 1 - b / 2 := by linarith
  have eB : expUB v μA μB = b / 2 := by linarith
  refine ⟨hUA, hUB, ⟨hA, hB, ?_, ?_⟩, eA, eB⟩
  · show U v μB 1 - expUA v μA μB ≤ 0
    linarith
  · show U v μA b - expUB v μA μB ≤ 0
    linarith
