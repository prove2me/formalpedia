-- Prove2me | solution 1 for Bathtub.exists_max_setLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:18:33.693367+00:00
-- url     : https://prove2.me/submissions/45dc4d90-c515-4804-958f-d2383515f645

import Mathlib.Probability.CDF
import Theorems.hex_73.hex_59.Thm_Bathtub_setLIntegral_le_of_level

open MeasureTheory Set Filter Topology

namespace BathtubExistsAux

/-- In an atomless finite measure on `ℝ`, every measurable set contains measurable subsets of
every intermediate mass. -/
lemma exists_subset_measure_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0)
    (E : Set ℝ) (hE : MeasurableSet E) (r : ENNReal) (hr : r ≤ μ E) :
    ∃ C ⊆ E, MeasurableSet C ∧ μ C = r := by
  by_cases hr0 : r = 0
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simp [hr0]⟩
  by_cases hrE : r = μ E
  · exact ⟨E, subset_refl _, hE, hrE.symm⟩
  have hrlt : r < μ E := lt_of_le_of_ne hr hrE
  set m := μ E with hm
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hrlt; exact absurd hrlt (not_lt.2 (zero_le))
  have hmtop : m ≠ ⊤ := measure_ne_top μ E
  set ν := μ.restrict E with hν
  set P : Measure ℝ := m⁻¹ • ν with hP
  haveI hPprob : IsProbabilityMeasure P := by
    constructor
    rw [hP, Measure.smul_apply, hν, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmtop]
  have hPsing : ∀ x, P {x} = 0 := by
    intro x
    rw [hP, Measure.smul_apply, hν, Measure.restrict_apply (measurableSet_singleton x),
      smul_eq_mul]
    have : μ ({x} ∩ E) = 0 := measure_mono_null inter_subset_left (hμ x)
    rw [this, mul_zero]
  -- continuity of the CDF of `P`
  have hcont : Continuous (ProbabilityTheory.cdf P) := by
    have hmono : Monotone ⇑(ProbabilityTheory.cdf P) := (ProbabilityTheory.cdf P).mono
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
    have hr' : Function.rightLim (⇑(ProbabilityTheory.cdf P)) x = ProbabilityTheory.cdf P x :=
      ((ProbabilityTheory.cdf P).right_continuous x).rightLim_eq
    have hl : Function.leftLim (⇑(ProbabilityTheory.cdf P)) x = ProbabilityTheory.cdf P x := by
      have h1 := (ProbabilityTheory.cdf P).measure_singleton x
      rw [ProbabilityTheory.measure_cdf, hPsing x] at h1
      have h2 : ProbabilityTheory.cdf P x - Function.leftLim (⇑(ProbabilityTheory.cdf P)) x ≤ 0 :=
        ENNReal.ofReal_eq_zero.1 h1.symm
      have h3 : Function.leftLim (⇑(ProbabilityTheory.cdf P)) x ≤ ProbabilityTheory.cdf P x :=
        hmono.leftLim_le le_rfl
      linarith
    rw [hl, hr']
  have hrm_top : r / m ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_lt hrlt) hm0
  set y : ℝ := (r / m).toReal with hy
  have hy0 : 0 < y := by
    rw [hy]
    apply ENNReal.toReal_pos _ hrm_top
    exact ENNReal.div_ne_zero.2 ⟨hr0, hmtop⟩
  have hy1 : y < 1 := by
    rw [hy]
    have : r / m < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl hm0) (Or.inl hmtop), one_mul]; exact hrlt
    have h2 := ENNReal.toReal_strict_mono ENNReal.one_ne_top this
    simpa using h2
  obtain ⟨x1, hx1⟩ : ∃ x1, ProbabilityTheory.cdf P x1 < y :=
    ((ProbabilityTheory.tendsto_cdf_atBot P).eventually (gt_mem_nhds hy0)).exists
  obtain ⟨x2, hx2⟩ : ∃ x2, y < ProbabilityTheory.cdf P x2 :=
    ((ProbabilityTheory.tendsto_cdf_atTop P).eventually (lt_mem_nhds hy1)).exists
  obtain ⟨x, hx⟩ := intermediate_value_univ x1 x2 hcont ⟨hx1.le, hx2.le⟩
  refine ⟨E ∩ Iic x, inter_subset_left, hE.inter measurableSet_Iic, ?_⟩
  have h1 : P (Iic x) = ENNReal.ofReal y := by
    rw [← ProbabilityTheory.ofReal_cdf, hx]
  rw [hP, Measure.smul_apply, hν, Measure.restrict_apply measurableSet_Iic, smul_eq_mul, hy,
    ENNReal.ofReal_toReal hrm_top] at h1
  rw [inter_comm]
  calc μ (Iic x ∩ E) = m * (m⁻¹ * μ (Iic x ∩ E)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmtop, one_mul]
    _ = m * (r / m) := by rw [h1]
    _ = r := ENNReal.mul_div_cancel hm0 hmtop

end BathtubExistsAux

open BathtubExistsAux in
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0)
    (g : ℝ → ℝ) (hg : Measurable g) (S : Set ℝ) (hS : MeasurableSet S) (k : ENNReal) :
    ∃ a ⊆ S, MeasurableSet a ∧ μ a ≤ k ∧
      ∀ b ⊆ S, MeasurableSet b → μ b ≤ k →
        ∫⁻ x in b, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x in a, ENNReal.ofReal (g x) ∂μ := by
  set mset : ℝ → Set ℝ := fun t => S ∩ {x | t < g x} with hmset
  have hmeas : ∀ t, MeasurableSet (mset t) := fun t =>
    hS.inter (measurableSet_lt measurable_const hg)
  have hanti : ∀ t t', t ≤ t' → mset t' ⊆ mset t := by
    intro t t' h x hx; exact ⟨hx.1, lt_of_le_of_lt h hx.2⟩
  by_cases hA : μ (mset 0) ≤ k
  · -- every positive-gain product fits
    refine ⟨mset 0, inter_subset_left, hmeas 0, hA, fun b hbS hb _ => ?_⟩
    refine Bathtub.setLIntegral_le_of_level μ _ _ _ (hmeas 0) hb 0
      (Eventually.of_forall fun x _ _ => zero_le)
      (Eventually.of_forall fun x hxb hxa => ?_) (Or.inr rfl)
    have : ¬ (0 < g x) := fun h => hxa ⟨hbS hxb, h⟩
    rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 this)]
  push Not at hA
  by_cases hk0 : k = 0
  · refine ⟨∅, empty_subset _, MeasurableSet.empty, by simp, fun b _ _ hbk => ?_⟩
    rw [hk0, nonpos_iff_eq_zero] at hbk
    rw [Measure.restrict_eq_zero.2 hbk]
    simp
  have hkpos : 0 < k := pos_iff_ne_zero.2 hk0
  set T : Set ℝ := {t | 0 ≤ t ∧ μ (mset t) ≤ k} with hT
  have hTne : T.Nonempty := by
    have hiInter : (⋂ n : ℕ, mset (n : ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_ge (g x)
      exact ⟨n, fun h => absurd h.2 (not_lt.2 hn)⟩
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => mset (n : ℝ))
      (fun n => (hmeas n).nullMeasurableSet)
      (fun n n' h => hanti _ _ (Nat.cast_le.2 h)) ⟨0, measure_ne_top μ _⟩
    rw [hiInter, measure_empty] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hkpos)).exists
    exact ⟨n, Nat.cast_nonneg n, le_of_lt hn⟩
  have hTbdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set t0 := sInf T with ht0
  have ht0nn : 0 ≤ t0 := le_csInf hTne fun t ht => ht.1
  -- the strict upper level set at t0 fits
  have hup : μ (mset t0) ≤ k := by
    set s : ℕ → Set ℝ := fun n => mset (t0 + 1 / ((n : ℝ) + 1)) with hs
    have hmono : Monotone s := by
      intro n n' h
      apply hanti
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by have := Nat.cast_le (α := ℝ).2 h; linarith)
      linarith
    have hU : (⋃ n, s n) = mset t0 := by
      ext x
      simp only [hs, hmset, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨n, hxS, hx⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hxS, by linarith⟩
      · rintro ⟨hxS, hx⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, hxS, by linarith⟩
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at ht
    refine le_of_tendsto' ht fun n => ?_
    obtain ⟨t, htT, htlt⟩ := exists_lt_of_csInf_lt hTne
      (show sInf T < t0 + 1 / ((n : ℝ) + 1) by
        rw [← ht0]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact le_trans (measure_mono (hanti _ _ htlt.le)) htT.2
  have ht0pos : 0 < t0 := by
    rcases ht0nn.lt_or_eq with h | h
    · exact h
    · rw [← h] at hup; exact absurd hA (not_lt.2 hup)
  -- the weak upper level set at t0 has mass at least k
  have hlow : k ≤ μ (S ∩ {x | t0 ≤ g x}) := by
    set s : ℕ → Set ℝ := fun n => mset (t0 - 1 / ((n : ℝ) + 1)) with hs
    have hanti' : Antitone s := by
      intro n n' h
      apply hanti
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by have := Nat.cast_le (α := ℝ).2 h; linarith)
      linarith
    have hI : (⋂ n, s n) = S ∩ {x | t0 ≤ g x} := by
      ext x
      simp only [hs, hmset, mem_iInter, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        have := (h n).2
        linarith
      · rintro ⟨hxS, hx⟩ n
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hxS, by linarith⟩
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun n => (hmeas _).nullMeasurableSet) hanti' ⟨0, measure_ne_top μ _⟩
    rw [hI] at ht
    refine ge_of_tendsto' ht fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hnn : 0 ≤ t0 - 1 / ((n : ℝ) + 1)
    · by_contra hcon
      push Not at hcon
      have hmem : t0 - 1 / ((n : ℝ) + 1) ∈ T := ⟨hnn, hcon.le⟩
      have := csInf_le hTbdd hmem
      rw [← ht0] at this
      linarith
    · push Not at hnn
      exact le_trans hA.le (measure_mono (hanti _ _ hnn.le))
  -- split the tie set
  set E := S ∩ {x | g x = t0} with hE
  have hEmeas : MeasurableSet E := hS.inter (measurableSet_eq_fun hg measurable_const)
  have hsplit : S ∩ {x | t0 ≤ g x} = mset t0 ∪ E := by
    ext x
    simp only [hE, hmset, mem_inter_iff, mem_setOf_eq, mem_union]
    constructor
    · rintro ⟨hxS, hx⟩
      rcases hx.lt_or_eq with h | h
      · exact Or.inl ⟨hxS, h⟩
      · exact Or.inr ⟨hxS, h.symm⟩
    · rintro (⟨hxS, hx⟩ | ⟨hxS, hx⟩)
      · exact ⟨hxS, hx.le⟩
      · exact ⟨hxS, hx.ge⟩
  have hdisj : Disjoint (mset t0) E := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    simp only [mem_setOf_eq] at hx hx'
    linarith
  have hEmass : k - μ (mset t0) ≤ μ E := by
    rw [hsplit, measure_union hdisj hEmeas] at hlow
    exact tsub_le_iff_left.2 hlow
  obtain ⟨C, hCE, hCmeas, hCmass⟩ :=
    exists_subset_measure_eq μ hμ E hEmeas (k - μ (mset t0)) hEmass
  have hdisjC : Disjoint (mset t0) C := hdisj.mono_right hCE
  have hamass : μ (mset t0 ∪ C) = k := by
    rw [measure_union hdisjC hCmeas, hCmass, add_tsub_cancel_of_le hup]
  refine ⟨mset t0 ∪ C, union_subset inter_subset_left (hCE.trans inter_subset_left),
    (hmeas t0).union hCmeas, hamass.le, fun b hbS hb hbk => ?_⟩
  refine Bathtub.setLIntegral_le_of_level μ _ _ _ ((hmeas t0).union hCmeas) hb
    (ENNReal.ofReal t0) (Eventually.of_forall fun x hxa _ => ?_)
    (Eventually.of_forall fun x hxb hxa => ?_) (Or.inl (hamass ▸ hbk))
  · apply ENNReal.ofReal_le_ofReal
    rcases hxa with ⟨-, hx⟩ | hx
    · exact le_of_lt hx
    · exact (hCE hx).2.ge
  · apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push Not at hlt
    exact hxa (Or.inl ⟨hbS hxb, hlt⟩)
