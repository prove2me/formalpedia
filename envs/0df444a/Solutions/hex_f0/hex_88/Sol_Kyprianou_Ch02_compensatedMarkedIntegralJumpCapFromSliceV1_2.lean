-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedMarkedIntegralJumpCapFromSliceV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:36:49.119159+00:00
-- url     : https://prove2.me/submissions/e8542cc0-d36a-4faa-be71-075362076c9b

import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem aux_sn
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1)
    (T t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T) (c : ℝ) (hc : 0 ≤ c)
    (hcut : μ (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ
      {x : ℝ | c < |x| ∧ |x| < 1}) = 0)
    (hslice : μ ({(t : ℝ)} ×ˢ A) ≤ 1) :
    |∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ| ≤ c := by
  set S := ({(t : ℝ)} ×ˢ A) with hS
  haveI : IsFiniteMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt hslice ENNReal.one_lt_top⟩
  have hae : ∀ᵐ z ∂(μ.restrict S), ‖z.2‖ ≤ c := by
    rw [ae_iff, Measure.restrict_apply' ((measurableSet_singleton _).prod hA)]
    apply measure_mono_null _ hcut
    intro z ⟨hz1, hz2⟩
    simp only [Set.mem_setOf_eq, not_le, Real.norm_eq_abs] at hz1
    simp only [hS, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_Ioc] at hz2 ⊢
    refine ⟨⟨?_, ?_⟩, hz1, hsmall _ hz2.2⟩
    · rw [hz2.1]; exact_mod_cast ht
    · rw [hz2.1]; exact_mod_cast htT
  have := norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have hm : (μ.restrict S).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hslice)
  nlinarith [measureReal_nonneg (μ := μ.restrict S) (s := Set.univ)]

theorem aux_lj
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1) (t : ℝ≥0) (ht : 0 < t)
    (hfin : μ (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) < ⊤) :
    (∫ z in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) -
      (∫ z in Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) =
      ∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hunion : Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A = (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A) ∪ ({(t : ℝ)} ×ˢ A) := by
    rw [← Set.union_prod, Set.Ioo_union_right htpos]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A) ({(t : ℝ)} ×ˢ A) := by
    apply Set.disjoint_prod.mpr; left
    rw [Set.disjoint_singleton_right]; simp
  have hint : IntegrableOn (fun z : ℝ × ℝ => z.2) (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) μ := by
    refine Measure.integrableOn_of_bounded (M := 1) hfin.ne measurable_snd.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioc.prod hA)]
    exact Filter.Eventually.of_forall fun z hz => by
      rw [Real.norm_eq_abs]; exact (hsmall _ hz.2).le
  rw [hunion] at hint ⊢
  rw [setIntegral_union hdisj ((measurableSet_singleton _).prod hA)
    (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  ring

theorem solution
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1)
    (T t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T)
    (hfin : μ (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ A) < ⊤)
    (c k : ℝ) (hc : 0 ≤ c)
    (hcut : μ (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ
      {x : ℝ | c < |x| ∧ |x| < 1}) = 0)
    (hslice : μ ({(t : ℝ)} ×ˢ A) ≤ 1) :
    ∃ l : ℝ,
      Tendsto (fun s : ℝ≥0 =>
        (∫ z in (Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A), z.2 ∂μ) - (s : ℝ) * k)
        (nhdsWithin t (Set.Iio t)) (nhds l) ∧
      |(∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A), z.2 ∂μ) -
        (t : ℝ) * k - l| ≤ c := by
  set R := Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ A with hR
  have hRm : MeasurableSet R := measurableSet_Ioc.prod hA
  set ν := μ.restrict R with hν
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  set J := ∫ z in (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A), z.2 ∂μ with hJ
  refine ⟨J - (t : ℝ) * k, ?_, ?_⟩
  · -- rewrite each integral through ν
    have hrw : ∀ s : ℝ≥0, s ≤ T → (∫ z in (Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A), z.2 ∂μ) =
        ∫ z, (Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A).indicator (fun z : ℝ × ℝ => z.2) z ∂ν := by
      intro s hs
      rw [integral_indicator (measurableSet_Ioc.prod hA), hν, Measure.restrict_restrict
        (measurableSet_Ioc.prod hA), Set.inter_eq_left.mpr]
      exact Set.prod_mono (Set.Ioc_subset_Ioc le_rfl (by exact_mod_cast hs)) le_rfl
    have hJrw : J = ∫ z, (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A).indicator (fun z : ℝ × ℝ => z.2) z ∂ν := by
      rw [hJ, integral_indicator (measurableSet_Ioo.prod hA), hν, Measure.restrict_restrict
        (measurableSet_Ioo.prod hA), Set.inter_eq_left.mpr]
      exact Set.prod_mono (fun x hx => ⟨hx.1, hx.2.le.trans (by exact_mod_cast htT)⟩) le_rfl
    have hlim : Tendsto (fun s : ℝ≥0 =>
        ∫ z, (Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A).indicator (fun z : ℝ × ℝ => z.2) z ∂ν)
        (nhdsWithin t (Set.Iio t)) (nhds J) := by
      rw [hJrw]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
        (integrable_const 1) ?_
      · exact Filter.Eventually.of_forall fun s =>
          (measurable_snd.indicator (measurableSet_Ioc.prod hA)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun s => ?_
        rw [hν, ae_restrict_iff' hRm]
        refine Filter.Eventually.of_forall fun z hz => ?_
        by_cases hzs : z ∈ Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A
        · rw [Set.indicator_of_mem hzs, Real.norm_eq_abs]; exact (hsmall _ hz.2).le
        · rw [Set.indicator_of_notMem hzs]; simp
      · refine Filter.Eventually.of_forall fun z => ?_
        by_cases hz1 : z.1 < (t : ℝ)
        · -- eventually s > z.1
          have hev : ∀ᶠ s : ℝ≥0 in nhdsWithin t (Set.Iio t), z.1 < (s : ℝ) ∧ (s : ℝ) < t := by
            rcases lt_or_ge z.1 0 with hneg | hnn
            · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
              exact ⟨lt_of_lt_of_le hneg (NNReal.coe_nonneg s), by exact_mod_cast hs⟩
            · have hz1' : z.1.toNNReal < t := by
                rw [Real.toNNReal_lt_iff_lt_coe hnn]; exact hz1
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Ioi_mem_nhds hz1')] with s (hs : s < t) (hs2 : z.1.toNNReal < s)
              refine ⟨?_, by exact_mod_cast hs⟩
              have := (Real.toNNReal_lt_iff_lt_coe hnn).mp hs2
              exact this
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with s hs
          by_cases hzA : z.2 ∈ A
          · by_cases hz0 : 0 < z.1
            · rw [Set.indicator_of_mem (show z ∈ Set.Ioo (0:ℝ) t ×ˢ A from ⟨⟨hz0, hz1⟩, hzA⟩),
                Set.indicator_of_mem (show z ∈ Set.Ioc (0:ℝ) s ×ˢ A from ⟨⟨hz0, hs.1.le⟩, hzA⟩)]
            · rw [Set.indicator_of_notMem (fun h => hz0 h.1.1),
                Set.indicator_of_notMem (fun h => hz0 h.1.1)]
          · rw [Set.indicator_of_notMem (fun h => hzA h.2),
              Set.indicator_of_notMem (fun h => hzA h.2)]
        · push_neg at hz1
          apply tendsto_const_nhds.congr'
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
          have hs' : (s : ℝ) < t := by exact_mod_cast hs
          rw [Set.indicator_of_notMem (fun h => by linarith [h.1.2]),
            Set.indicator_of_notMem (fun h => by linarith [h.1.2])]
    have hT' : ∀ᶠ s : ℝ≥0 in nhdsWithin t (Set.Iio t), s ≤ T := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t) using hs.le.trans htT
    have h1 : Tendsto (fun s : ℝ≥0 => (∫ z in (Set.Ioc (0 : ℝ) (s : ℝ) ×ˢ A), z.2 ∂μ))
        (nhdsWithin t (Set.Iio t)) (nhds J) :=
      hlim.congr' (by filter_upwards [hT'] with s hs using (hrw s hs).symm)
    have h2 : Tendsto (fun s : ℝ≥0 => (s : ℝ) * k) (nhdsWithin t (Set.Iio t)) (nhds ((t : ℝ) * k)) :=
      ((NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds).mul_const k
    exact h1.sub h2
  · have hfin_t : μ (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc le_rfl (by exact_mod_cast htT))
        le_rfl)) hfin
    have e := aux_lj μ A hA hsmall t ht hfin_t
    have b := aux_sn μ A hA hsmall T t ht htT c hc hcut hslice
    have : (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A), z.2 ∂μ) - (t : ℝ) * k - (J - (t : ℝ) * k) =
        ∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ := by rw [← e, hJ]; ring
    rw [this]; exact b
