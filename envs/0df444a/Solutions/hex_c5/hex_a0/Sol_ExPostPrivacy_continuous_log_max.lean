-- Prove2me | solution 1 for ExPostPrivacy.continuous_log_max
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:33:08.683498+00:00
-- url     : https://prove2.me/submissions/bbfe61f7-dbe0-43f5-8ba9-73caf0032698

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}

private def band (X : ℝ≥0 → Ω → ℝ) (a b : ℝ) (I : Finset ℝ≥0) :=
  ⋃ t ∈ I, X t ⁻¹' Set.Icc a b

omit [IsProbabilityMeasure μ] in
private theorem band_meas (hm : Martingale X F μ) (a b : ℝ) {t : ℝ≥0} {I : Finset ℝ≥0}
    (h : ∀ s ∈ I, s ≤ t) : MeasurableSet[F t] (band X a b I) := by
  apply Finset.measurableSet_biUnion
  intro s hs
  exact F.mono (h s hs) _ ((hm.stronglyAdapted s).measurable measurableSet_Icc)

private theorem finite_bound (hm : Martingale X F μ) (a b : ℝ) {T : ℝ≥0} (I : Finset ℝ≥0)
    (h : ∀ s ∈ I, s ≤ T) :
    μ.real (band X a b I) * a ≤ (∫ w in band X a b I, X T w ∂μ) ∧
    (∫ w in band X a b I, X T w ∂μ) ≤ μ.real (band X a b I) * b := by
  induction I using Finset.induction_on_max with
  | empty => simp [band]
  | insert t I hi ih =>
    let A := band X a b I
    let D := (X t ⁻¹' Set.Icc a b) \ A
    have ht : t ≤ T := h _ (Finset.mem_insert_self _ _)
    have ih' := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
    have hmD : MeasurableSet[F t] D :=
      ((hm.stronglyAdapted t).measurable measurableSet_Icc).diff
        (band_meas hm a b (fun s hs => (hi s hs).le))
    have hd : MeasurableSet D := F.le t _ hmD
    have he : band X a b (insert t I) = A ∪ D := by
      ext w
      simp only [A,D,band,Finset.mem_insert,Set.mem_union,Set.mem_sdiff,Set.mem_iUnion]
      simp only [exists_prop, or_and_right, exists_or, exists_eq_left]
      have aux (p q : Prop) : p ∨ q ↔ q ∨ p ∧ ¬q := by tauto
      exact aux _ _
    have hdis : Disjoint A D := Set.disjoint_left.mpr (fun w ha hd => hd.2 ha)
    have hl : μ.real D * a ≤ ∫ w in D, X T w ∂μ := by
      rw [← hm.setIntegral_eq ht hmD]
      have hh := setIntegral_mono_on (integrable_const a).integrableOn (hm.integrable t).integrableOn
        hd (fun w hw => hw.1.1)
      simpa only [setIntegral_const, smul_eq_mul] using hh
    have hu : (∫ w in D, X T w ∂μ) ≤ μ.real D * b := by
      rw [← hm.setIntegral_eq ht hmD]
      have hh := setIntegral_mono_on (hm.integrable t).integrableOn (integrable_const b).integrableOn
        hd (fun w hw => hw.1.2)
      simpa only [setIntegral_const, smul_eq_mul] using hh
    rw [he, measureReal_union hdis hd, setIntegral_union hdis hd (hm.integrable T).integrableOn
      (hm.integrable T).integrableOn, add_mul, add_mul]
    exact ⟨add_le_add ih'.1 hl,add_le_add ih'.2 hu⟩

private def grid (T : ℝ≥0) (n : ℕ) := min (TopologicalSpace.denseSeq ℝ≥0 n) T
private def crossed (X : ℝ≥0 → Ω → ℝ) (a b : ℝ) (T : ℝ≥0) :=
  ⋃ n, X (grid T n) ⁻¹' Set.Icc a b

omit [IsProbabilityMeasure μ] in
private theorem crossed_meas (hm : Martingale X F μ) (a b : ℝ) (T : ℝ≥0) :
    MeasurableSet (crossed X a b T) := MeasurableSet.iUnion (fun n =>
      F.le (grid T n) _ ((hm.stronglyAdapted _).measurable measurableSet_Icc))

private theorem dense_bound (hm : Martingale X F μ) (a b : ℝ) (T : ℝ≥0) :
    μ.real (crossed X a b T) * a ≤ (∫ w in crossed X a b T, X T w ∂μ) ∧
    (∫ w in crossed X a b T, X T w ∂μ) ≤ μ.real (crossed X a b T) * b := by
  let I := fun n => (Finset.range n).image (grid T)
  let E := fun n => band X a b (I n)
  have h (n : ℕ) : ∀ s ∈ I n, s ≤ T := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact min_le_right _ _
  have he (n : ℕ) : MeasurableSet (E n) := F.le T _ (band_meas hm a b (h n))
  have hmono : Monotone E := by
    intro i j hij w hw
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr
      ⟨s, Finset.image_mono (grid T) (Finset.range_mono hij) hs, hx⟩
  have hU : crossed X a b T = ⋃ n, E n := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw
      exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr
        ⟨grid T n,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),hn⟩⟩
    · intro hw
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw
      obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact Set.mem_iUnion.mpr ⟨i,hx⟩
  have ht := tendsto_setIntegral_of_monotone he hmono (hm.integrable T).integrableOn
  have ht' := tendsto_setIntegral_of_monotone he hmono (integrable_const (μ := μ) (1:ℝ)).integrableOn
  simp only [setIntegral_const, smul_eq_mul, mul_one] at ht'
  rw [hU]
  exact ⟨le_of_tendsto_of_tendsto' (ht'.mul_const a) ht (fun n => (finite_bound hm a b (I n) (h n)).1),
    le_of_tendsto_of_tendsto' ht (ht'.mul_const b) (fun n => (finite_bound hm a b (I n) (h n)).2)⟩

omit m in
private theorem cross_of_lt {a b : ℝ} {T : ℝ≥0} {w : Ω} (hw : Continuous (fun t => X t w))
    (hs : X 0 w ≤ a) (hab : a < b) (he : ∃ t ≤ T, a < X t w) :
    w ∈ crossed X a b T := by
  obtain ⟨t,ht,hx⟩ := he
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hab hx)
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ t from zero_le)
    hw.continuousOn (show v ∈ Set.Icc (X 0 w) (X t w) from
      ⟨hs.trans hv.le,(hv'.trans_le (min_le_right _ _)).le⟩)
  change X u w = v at heu
  have hop : IsOpen {r : ℝ≥0 | X (min r T) w ∈ Set.Ioo a b} :=
    isOpen_Ioo.preimage (hw.comp (continuous_id.min continuous_const))
  have hne : {r : ℝ≥0 | X (min r T) w ∈ Set.Ioo a b}.Nonempty := by
    refine ⟨u,?_⟩
    change X (min u T) w ∈ Set.Ioo a b
    rw [min_eq_left (hu.2.trans ht),heu]
    exact ⟨hv,hv'.trans_le (min_le_left _ _)⟩
  obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hop hne
  exact Set.mem_iUnion.mpr ⟨n,hn.1.le,hn.2.le⟩

private def hits (X : ℝ≥0 → Ω → ℝ) (a : ℝ) := {w | ∃ t, a ≤ X t w}

private theorem mean_one (hm : Martingale X F μ) (h0 : ∀ᵐ w ∂μ, X 0 w = 1) (T : ℝ≥0) :
    (∫ w, X T w ∂μ) = 1 := by
  have he := hm.setIntegral_eq (show (0:ℝ≥0) ≤ T from zero_le) MeasurableSet.univ
  rw [Measure.restrict_univ, integral_congr_ae (show X 0 =ᵐ[μ] fun _ => (1:ℝ) from h0)] at he
  simpa using he.symm

private theorem upper (hm : Martingale X F μ) (h0 : ∀ᵐ w ∂μ, X 0 w = 1)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) (hn : ∀ t w, 0 ≤ X t w)
    {a : ℝ} (ha : 1 < a) :
    μ.real (hits X a) * a ≤ 1 := by
  let E := fun n : ℕ => {w | ∃ t ≤ (n:ℝ≥0), a ≤ X t w}
  have hmono : Monotone E := by
    rintro i j h w ⟨t,ht,hx⟩
    exact ⟨t,ht.trans (by exact_mod_cast h),hx⟩
  have heq : (⋃ n, E n) = hits X a := by
    ext w
    constructor
    · intro h
      obtain ⟨n,t,_,hx⟩ := Set.mem_iUnion.mp h
      exact ⟨t,hx⟩
    · rintro ⟨t,hx⟩
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact Set.mem_iUnion.mpr ⟨n,t,hn.le,hx⟩
  have hlim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (hits X a))) := by
    rw [← heq]
    exact ENNReal.tendsto_toReal (measure_ne_top μ _) |>.comp (tendsto_measure_iUnion_atTop hmono)
  refine le_of_tendsto ((hlim.mul_const a)) (Eventually.of_forall ?_)
  intro n
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictMono_tendsto' ha
  refine le_of_tendsto (hu'.const_mul (μ.real (E n))) (Eventually.of_forall ?_)
  intro j
  have ha' : 1 < u j := (hu j).1
  have hsub : E n ≤ᵐ[μ] crossed X (u j) a n := by
    filter_upwards [hc,h0] with w hw hw'
    rintro ⟨t,ht,hx⟩
    exact cross_of_lt hw (hw'.trans_le ha'.le) (hu j).2 ⟨t,ht,(hu j).2.trans_le hx⟩
  have hb : μ.real (E n) ≤ μ.real (crossed X (u j) a n) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  exact (mul_le_mul_of_nonneg_right hb (zero_le_one.trans ha'.le)).trans
    ((dense_bound hm _ _ _).1.trans ((setIntegral_le_integral (hm.integrable _)
      (ae_of_all _ (hn _))).trans (mean_one hm h0 _).le))

private theorem lower_bound (hm : Martingale X F μ) (h0 : ∀ᵐ w ∂μ, X 0 w = 1)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) (hn : ∀ t w, 0 ≤ X t w)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun t => X t w) atTop (𝓝 0))
    {a : ℝ} (ha : 1 < a) :
    1 ≤ μ.real (hits X a) * a := by
  have hpos := zero_lt_one.trans ha
  let Y := fun (n : ℕ) w => min (X n w) a
  have hy (n : ℕ) (w : Ω) : 0 ≤ Y n w := le_min (hn _ _) hpos.le
  have hi (n : ℕ) : Integrable (Y n) μ := by
    have hm' : Measurable (X n) := (hm.stronglyAdapted _).measurable.mono (F.le _) le_rfl
    refine (integrable_const a).mono (hm'.min measurable_const).aestronglyMeasurable ?_
    filter_upwards with w
    change ‖Y n w‖ ≤ ‖a‖
    rw [Real.norm_of_nonneg (hy n w), Real.norm_of_nonneg hpos.le]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ w, Y n w ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => a)
      (F := Y) (f := fun _ => 0) (fun n => (hi n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (hy n w)]
        exact min_le_right _ _) (by
        filter_upwards [ht] with w hw
        simpa only [min_eq_left hpos.le] using!
          (hw.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).min (tendsto_const_nhds (x := a)))
    simpa using h
  obtain ⟨v,_,hv',hvlim⟩ := exists_seq_strictAnti_tendsto a
  refine ge_of_tendsto (hvlim.const_mul (μ.real (hits X a))) (Eventually.of_forall ?_)
  intro j
  let b := v j
  have hab : a < b := hv' j
  have hl := hlim.const_add (μ.real (hits X a) * b)
  rw [add_zero] at hl
  refine ge_of_tendsto hl (Eventually.of_forall ?_)
  intro n
  let D := crossed X a b n
  have hd := crossed_meas hm a b n
  have hs : D ⊆ hits X a := by
    intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    exact ⟨_,hi.1⟩
  have hd' : (∫ w in D, X n w ∂μ) ≤ μ.real (hits X a) * b :=
    (dense_bound hm _ _ _).2.trans (mul_le_mul_of_nonneg_right (measureReal_mono hs)
      (hpos.trans hab).le)
  have hc' : (∫ w in Dᶜ, X n w ∂μ) ≤ ∫ w, Y n w ∂μ := by
    refine le_trans ?_ (setIntegral_le_integral (s := Dᶜ) (hi n) (ae_of_all _ (hy n)))
    apply integral_mono_ae (hm.integrable _).integrableOn (hi n).integrableOn
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae h0, ae_restrict_mem hd.compl]
      with w hw hs hw'
    have hle : X n w ≤ a := le_of_not_gt (fun h =>
      hw' (cross_of_lt hw (hs.trans_le ha.le) hab ⟨n,le_rfl,h⟩))
    exact le_min le_rfl hle
  have h := add_le_add hd' hc'
  rw [integral_add_compl hd (hm.integrable _), mean_one hm h0] at h
  exact h
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : ℝ≥0 → Ω → ℝ)
    (h0 : ∀ᵐ w ∂μ, L 0 w = 0)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => L t w))
    (ht : ∀ᵐ w ∂μ, Tendsto (fun t => Real.exp (L t w)) atTop (𝓝 0))
    (hm : ∃ F : Filtration ℝ≥0 m, Martingale (fun t w => Real.exp (L t w)) F μ)
    (c : ℝ) (hp : 0 < c) :
    μ {w | ∃ t, c ≤ L t w} = ENNReal.ofReal (Real.exp (-c)) := by
  obtain ⟨F,hF⟩ := hm
  let X := fun t w => Real.exp (L t w)
  have hx : ∀ᵐ w ∂μ, X 0 w = 1 := h0.mono (fun w hw => by simp [X,hw])
  have hX : ∀ᵐ w ∂μ, Continuous (fun t => X t w) := hc.mono (fun w hw => hw.rexp)
  have hn (t : ℝ≥0) (w : Ω) : 0 ≤ X t w := (Real.exp_pos _).le
  have ha : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hp
  have hu := upper hF hx hX hn ha
  have hl := lower_bound hF hx hX hn ht ha
  have he : μ.real (hits X (Real.exp c)) = Real.exp (-c) := by
    rw [Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos c).ne']
    exact le_antisymm hu hl
  have hh : {w | ∃ t, c ≤ L t w} = hits X (Real.exp c) := by simp [hits,X]
  rw [hh, ← he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
