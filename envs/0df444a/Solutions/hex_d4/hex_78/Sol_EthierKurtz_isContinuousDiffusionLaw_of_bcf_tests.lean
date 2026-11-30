-- Prove2me | solution 1 for EthierKurtz.isContinuousDiffusionLaw_of_bcf_tests
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:09:05.963674+00:00
-- url     : https://prove2.me/submissions/bac61684-d504-4607-a590-29088fab2cc1

import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.M1aux

variable {E : Type*} [NormedAddCommGroup E]

lemma exists_lt_iff_rat {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    (∃ t, t ≤ T ∧ c < g (y t)) ↔
      (c < g (y T) ∨ ∃ q : ℚ, (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)) := by
  constructor
  · rintro ⟨t, htT, ht⟩
    rcases eq_or_lt_of_le htT with h | h
    · exact Or.inl (h ▸ ht)
    · right
      have hc : ContinuousWithinAt (fun u => g (y u)) (Set.Ici t) t :=
        hg.continuousAt.comp_continuousWithinAt (hy t)
      have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, c < g (y u) :=
        hc.eventually (isOpen_Ioi.mem_nhds ht)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hlt : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) := by
        apply lt_min (by linarith) (by exact_mod_cast h)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
      refine ⟨q, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact le_trans hq2.le (min_le_right _ _)
      · apply hδ'
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0,
            abs_of_nonneg (by linarith)]
          linarith [min_le_left ((t : ℝ) + δ) (T : ℝ)]
        · show t ≤ (q : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨T, le_rfl, h⟩
    · exact ⟨_, hq, h⟩

/-- The measurable path event `∃ t ≤ T, c < g (y t)`, written through countably many times. -/
def evGt (g : E → ℝ) (c : ℝ) (T : ℝ≥0) : Set (ℝ≥0 → E) :=
  {y | c < g (y T)} ∪ ⋃ q : ℚ, {y | (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)}

lemma measurableSet_evGt [MeasurableSpace E] [OpensMeasurableSpace E] {g : E → ℝ}
    (hg : Continuous g) (c : ℝ) (T : ℝ≥0) : MeasurableSet (evGt g c T) := by
  unfold evGt
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact measurableSet_lt measurable_const (hg.measurable.comp (measurable_pi_apply T))
  · by_cases hq : (q : ℝ).toNNReal ≤ T
    · simp only [hq, true_and]
      exact measurableSet_lt measurable_const
        (hg.measurable.comp (measurable_pi_apply _))
    · simp [hq]

lemma mem_evGt_iff {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    y ∈ evGt g c T ↔ ∃ t, t ≤ T ∧ c < g (y t) := by
  rw [exists_lt_iff_rat hy hg]
  simp [evGt]


section exit
variable {d : ℕ} {Ω : Type*}

lemma lt_exit_of_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {c r : ℝ} (hcr : c < r) {s0 : ℝ≥0} (h : ∀ u, u ≤ s0 → ‖X u w‖ ≤ c) :
    (s0 : WithTop ℝ≥0) < diffusionExit X r w := by
  set m := (c + r) / 2 with hm
  have hcm : c < m := by rw [hm]; linarith
  have hmr : m < r := by rw [hm]; linarith
  have hc : ContinuousWithinAt (fun u => ‖X u w‖) (Set.Ici s0) s0 :=
    continuous_norm.continuousAt.comp_continuousWithinAt (hr s0)
  have hev : ∀ᶠ u in 𝓝[Set.Ici s0] s0, ‖X u w‖ < m :=
    hc.eventually (Iio_mem_nhds (lt_of_le_of_lt (h s0 le_rfl) hcm))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hbound : ∀ u : ℝ≥0, (u : ℝ) < s0 + δ → ‖X u w‖ ≤ m := by
    intro u hu
    rcases le_or_gt u s0 with h1 | h1
    · exact (h u h1).trans hcm.le
    · refine (hδ' ⟨?_, h1.le⟩).le
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by
        have := NNReal.coe_lt_coe.2 h1; linarith)]
      linarith
  set s1 : ℝ≥0 := s0 + (δ / 2).toNNReal with hs1
  have hs1r : (s1 : ℝ) = s0 + δ / 2 := by
    rw [hs1, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
  have hlt : (s0 : WithTop ℝ≥0) < s1 := by
    exact_mod_cast (show s0 < s1 by
      rw [← NNReal.coe_lt_coe, hs1r]; linarith)
  refine lt_of_lt_of_le hlt ?_
  unfold diffusionExit
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  by_contra hcon
  have hss : (s : ℝ) < s1 := by exact_mod_cast (not_le.1 hcon)
  have hsδ : (s : ℝ) < s0 + δ := by linarith
  rcases hs with hs | ⟨hs0, hs⟩
  · linarith [hbound s hsδ]
  · obtain ⟨a, ha⟩ := hl s hs0
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have hlim : Function.leftLim (fun u => X u w) s = a := leftLim_eq_of_tendsto ha
    have hna : ‖a‖ ≤ m := by
      have := ha.norm
      refine le_of_tendsto this ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hbound u (by have : (u : ℝ) < s := hu; linarith)
    rw [hlim] at hs
    linarith

lemma lt_exit_of_stopped_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {c r : ℝ} (hcr : c < r) {T : ℝ≥0}
    (h : ∀ u, u ≤ T → ‖stoppedProcess X (diffusionExit X r) u w‖ ≤ c) :
    (T : WithTop ℝ≥0) < diffusionExit X r w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ≥0, diffusionExit X r w = s0 := by
    cases hτ : diffusionExit X r w with
    | top => rw [hτ] at hcon; exact absurd hcon (not_le.2 (WithTop.coe_lt_top T))
    | coe s0 => exact ⟨s0, rfl⟩
  have hs0T : s0 ≤ T := by rw [hs0] at hcon; exact_mod_cast hcon
  have : (s0 : WithTop ℝ≥0) < diffusionExit X r w := by
    refine lt_exit_of_le X w hr hl hcr (fun u hu => ?_)
    have := h u (hu.trans hs0T)
    rwa [stoppedProcess_eq_of_le (by rw [hs0]; exact_mod_cast hu)] at this
  rw [hs0] at this
  exact lt_irrefl _ this

lemma stopped_eq_of_lt_exit (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω) {r : ℝ}
    {T : ℝ≥0} (hT : (T : WithTop ℝ≥0) < diffusionExit X r w) {u : ℝ≥0} (hu : u ≤ T) :
    stoppedProcess X (diffusionExit X r) u w = X u w :=
  stoppedProcess_eq_of_le (le_trans (by exact_mod_cast hu) hT.le)

end exit


section initial
variable {d : ℕ}

/-- A bounded continuous ramp: `0` on the ball of radius `m`, `1` outside radius `m+1`. -/
noncomputable def ramp (m : ℝ) : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (max 0 (‖x‖ - m)))
    (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor
      · have := le_max_left 0 (‖x‖ - m); have := le_min (zero_le_one) this; linarith
      · exact min_le_left _ _)

lemma ramp_apply (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ramp m x = min 1 (max 0 (‖x‖ - m)) := rfl

lemma ramp_nonneg (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ramp m x := by
  rw [ramp_apply]; exact le_min zero_le_one (le_max_left _ _)

lemma ramp_le_indicator (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ramp m x ≤ Set.indicator {x | m < ‖x‖} (fun _ => (1 : ℝ)) x := by
  rw [ramp_apply]
  by_cases h : m < ‖x‖
  · simp [h]
  · simp only [Set.indicator_of_notMem (show x ∉ {x | m < ‖x‖} from h)]
    push Not at h
    have : max 0 (‖x‖ - m) = 0 := max_eq_left (by linarith)
    rw [this]; simp

lemma indicator_le_ramp (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set.indicator {x | m + 1 < ‖x‖} (fun _ => (1 : ℝ)) x ≤ ramp m x := by
  rw [ramp_apply]
  by_cases h : m + 1 < ‖x‖
  · simp only [Set.indicator_of_mem (show x ∈ {x | m + 1 < ‖x‖} from h)]
    have : max 0 (‖x‖ - m) = ‖x‖ - m := max_eq_right (by linarith)
    rw [this, min_eq_left (by linarith)]
  · simp only [Set.indicator_of_notMem (show x ∉ {x | m + 1 < ‖x‖} from h)]
    exact le_min zero_le_one (le_max_left _ _)

lemma initial_tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X0 : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)) (hX0 : ∀ n, Measurable (X0 n))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hinitial : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (X0 n w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν)))
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | R < ‖X0 n w‖} ≤ ENNReal.ofReal η := by
  -- tail of ν
  have hanti : Antitone (fun m : ℕ => {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) := by
    intro i j hij x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hij) hx
  have hinter : (⋂ m : ℕ, {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact ⟨m, hm⟩
  have htend := tendsto_measure_iInter_atTop (μ := (ν : Measure (EuclideanSpace ℝ (Fin d))))
    (fun m => (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at htend
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  -- integral of ramp
  have hint_le : ∫ x, ramp (d := d) m x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) < η / 2 := by
    calc ∫ x, ramp (d := d) m x ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ x, Set.indicator {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}
            (fun _ => (1 : ℝ)) x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) := by
          refine integral_mono (BoundedContinuousFunction.integrable _ _) ?_ (ramp_le_indicator _)
          exact (integrable_const (1 : ℝ)).indicator
            (measurableSet_lt measurable_const measurable_norm)
      _ = (ν : Measure (EuclideanSpace ℝ (Fin d))).real
            {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖} := by
          rw [integral_indicator (measurableSet_lt measurable_const measurable_norm),
            setIntegral_const, smul_eq_mul, mul_one]
      _ < η / 2 := by
          rw [measureReal_def]
          rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact hm
  have hev := (hinitial (ramp (m : ℝ))).eventually (gt_mem_nhds hint_le)
  refine ⟨m + 1, hev.mono fun n hn => ?_⟩
  have hmeas : MeasurableSet {w | (m : ℝ) + 1 < ‖X0 n w‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (hX0 n))
  have h1 : (P n).real {w | (m : ℝ) + 1 < ‖X0 n w‖} ≤ ∫ w, ramp (d := d) m (X0 n w) ∂P n := by
    rw [show (P n).real {w | (m : ℝ) + 1 < ‖X0 n w‖} = ∫ w, Set.indicator
        {w | (m : ℝ) + 1 < ‖X0 n w‖} (fun _ => (1 : ℝ)) w ∂P n by
      rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) ?_ (fun w => ?_)
    · exact (BoundedContinuousFunction.integrable _ _).comp_measurable (hX0 n)
    · have := indicator_le_ramp (d := d) (m : ℝ) (X0 n w)
      simpa [Set.indicator] using this
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def]
  linarith

end initial


section coupling
variable {d : ℕ}

abbrev CPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}
abbrev DPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}

lemma measurable_snd_val (n : ℕ) :
    Measurable (fun z : CPath d × (ℕ → DPath d) => (z.2 n).val) :=
  measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)

lemma measurable_fst_val : Measurable (fun z : CPath d × (ℕ → DPath d) => z.1.val) :=
  measurable_subtype_coe.comp measurable_fst

lemma conv_pointwise {Q : Measure (CPath d × (ℕ → DPath d))}
    (hconv : ∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) :
    ∀ᵐ z ∂Q, ∀ t : ℝ≥0, Tendsto (fun n => (z.2 n).val t) atTop (𝓝 (z.1.val t)) := by
  filter_upwards [hconv] with z hz t
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz t ε hε] with n hn
  simpa using hn t le_rfl

lemma integral_path_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (CPath d × (ℕ → DPath d))} (n : ℕ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hY : ∀ t, Measurable (Y t))
    (hlaw : Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y t w) P)
    (F : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ) (hF : Measurable F) :
    ∫ z, F (z.2 n).val ∂Q = ∫ w, F (fun t => Y t w) ∂P := by
  have h1 := integral_map (μ := Q) (measurable_snd_val (d := d) n).aemeasurable
    hF.aestronglyMeasurable
  have h2 := integral_map (μ := P) (measurable_pi_lambda _ hY).aemeasurable
    hF.aestronglyMeasurable
  rw [← h1, ← h2, hlaw]

lemma measure_path_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (CPath d × (ℕ → DPath d))} (n : ℕ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hY : ∀ t, Measurable (Y t))
    (hlaw : Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y t w) P)
    (S : Set (ℝ≥0 → EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    Q {z | (z.2 n).val ∈ S} = P {w | (fun t => Y t w) ∈ S} := by
  have h1 := Measure.map_apply (μ := Q) (measurable_snd_val (d := d) n) hS
  have h2 := Measure.map_apply (μ := P) (measurable_pi_lambda _ hY) hS
  change Q ((fun z => (z.2 n).val) ⁻¹' S) = P ((fun w t => Y t w) ⁻¹' S)
  rw [← h1, hlaw, h2]

lemma coupling_initial_law {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d)) (hY : ∀ n t, Measurable (Y n t))
    (Q : Measure (CPath d × (ℕ → DPath d))) [IsProbabilityMeasure Q]
    (hlaw : ∀ n, Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y n t w) (P n))
    (hconv : ∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hinit : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (Y n 0 w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν))) :
    Measure.map (fun z => z.1.val 0) Q = ν := by
  have hm0 : Measurable (fun z : CPath d × (ℕ → DPath d) => z.1.val 0) :=
    (measurable_pi_apply 0).comp measurable_fst_val
  have : IsProbabilityMeasure (Measure.map (fun z => z.1.val 0) Q) :=
    Measure.isProbabilityMeasure_map hm0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => ?_)
  rw [integral_map hm0.aemeasurable f.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun n => ∫ z, f ((z.2 n).val 0) ∂Q) atTop
      (𝓝 (∫ z, f (z.1.val 0) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ (fun z => f.norm_coe_le_norm _)) ?_
    · exact (f.continuous.measurable.comp ((measurable_pi_apply 0).comp
        (measurable_snd_val n))).aestronglyMeasurable
    · filter_upwards [conv_pointwise hconv] with z hz
      exact (f.continuous.tendsto _).comp (hz 0)
  have heq : ∀ n, ∫ z, f ((z.2 n).val 0) ∂Q = ∫ w, f (Y n 0 w) ∂P n := fun n =>
    integral_path_transfer n (Y n) (hY n) (hlaw n) (fun y => f (y 0))
      (f.continuous.measurable.comp (measurable_pi_apply 0))
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique hlim (hinit f)

end coupling


section gen
variable {d : ℕ}

lemma contDiff_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma gen_continuous {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (diffusionMatrixOperator a b f) := by
  unfold diffusionMatrixOperator
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (continuous_apply_apply i j).comp ha
    · exact (contDiff_fderiv_apply (contDiff_fderiv_apply hf _) _).continuous
  · have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    exact h1.clm_apply hb

lemma gen_support_subset {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (diffusionMatrixOperator a b f) ⊆ tsupport f := by
  intro x hx
  by_contra hxs
  apply hx
  have h1 : fderiv ℝ f x = 0 := by
    exact fderiv_of_notMem_tsupport ℝ hxs
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 := by
    intro j
    have hsub : tsupport (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro y hy
      apply support_fderiv_subset (𝕜 := ℝ)
      intro h0; apply hy; simp [h0]
    exact fderiv_of_notMem_tsupport ℝ (fun h => hxs (hsub h))
  unfold diffusionMatrixOperator
  simp [h1, h2]

lemma gen_hasCompactSupport {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (diffusionMatrixOperator a b f) :=
  hfc.mono' (gen_support_subset f)

lemma gen_bounded {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ x, ‖diffusionMatrixOperator a b f x‖ ≤ C :=
  (gen_continuous ha hb hf).bounded_above_of_compact_support (gen_hasCompactSupport hfc)

lemma cadlag_bdd {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) :
    BddAbove ((fun u => ‖y u‖) '' Set.Iic T) := by
  have hloc : ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, ∃ C : ℝ, ∀ u ∈ U, ‖y u‖ ≤ C := by
    intro t
    have hR : ∀ᶠ u in 𝓝[Set.Ici t] t, ‖y u‖ < ‖y t‖ + 1 :=
      (continuous_norm.continuousAt.comp_continuousWithinAt (hr t)).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin d), ∀ᶠ u in 𝓝[<] t, ‖y u‖ < ‖a‖ + 1 := by
      rcases eq_zero_or_pos t with h0 | h0
      · refine ⟨0, Filter.mem_of_superset self_mem_nhdsWithin (fun u hu => ?_)⟩
        rw [h0] at hu; simp at hu
      · obtain ⟨a, ha⟩ := hl t h0
        exact ⟨a, (ha.norm).eventually (Iio_mem_nhds (lt_add_one _))⟩
    refine ⟨{u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)}, ?_, max (‖y t‖ + 1) (‖a‖ + 1),
      fun u hu => le_of_lt hu⟩
    have hR' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[Set.Ici t] t :=
      Filter.mem_of_superset hR (fun u (hu : ‖y u‖ < _) => show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_left _ _))
    have hL' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[<] t :=
      Filter.mem_of_superset ha (fun u (hu : ‖y u‖ < _) => show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_right _ _))
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨hL', hR'⟩
  choose U hU C hC using hloc
  obtain ⟨F, -, hF⟩ := (show IsCompact (Set.Iic T) by rw [← Set.Icc_bot]; exact isCompact_Icc).elim_nhds_subcover U (fun t _ => hU t)
  refine ⟨∑ t ∈ F, |C t|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨t, htF, hut⟩ := Set.mem_iUnion₂.1 (hF hu)
  calc ‖y u‖ ≤ C t := hC t u hut
    _ ≤ |C t| := le_abs_self _
    _ ≤ ∑ t ∈ F, |C t| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) htF

end gen


section rc
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]

lemma measurable_of_rightCont {y : ℝ≥0 → F} (hy : ∀ u, ContinuousWithinAt y (Set.Ici u) u) :
    Measurable y := by
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => (⌈(u : ℝ) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with hg
  have hgm : ∀ m, Measurable (fun u => y (g m u)) := by
    intro m
    have h1 : Measurable (fun u : ℝ≥0 => ⌈(u : ℝ) * 2 ^ m⌉₊) :=
      (measurable_coe_nnreal_real.mul_const _).nat_ceil
    exact (measurable_from_nat (f := fun j : ℕ => y ((j : ℝ≥0) / 2 ^ m))).comp h1
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun u => ?_)
  have hge : ∀ m, u ≤ g m u := by
    intro m
    rw [← NNReal.coe_le_coe, hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hle : ∀ m, (g m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hconv : Tendsto (fun m => g m u) atTop (𝓝[Set.Ici u] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => NNReal.coe_le_coe.2 (hge m)) hle
    have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    simpa using this
  exact (hy u).tendsto.comp hconv

end rc

section phi
variable {d : ℕ}

/-- The martingale-problem test functional of a path. -/
noncomputable def genPhi (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f (y t) - f (y s) - ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)) *
    ∏ i, h i (y (q i))

lemma genPhi_bound {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∃ K : ℝ, ∀ y, ‖genPhi a b f s t k q h y‖ ≤ K := by
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨CG, hCG⟩ := gen_bounded ha hb hf hfc
  refine ⟨(Cf + Cf + CG * |(t : ℝ) - s|) * ∏ i, ‖h i‖, fun y => ?_⟩
  unfold genPhi
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ (Finset.prod_le_prod (fun i _ => norm_nonneg _)
    (fun i _ => (h i).norm_coe_le_norm _)) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (le_trans (norm_nonneg _) (hCf (y t)) |>.trans (by
      have := norm_nonneg (f (y s)); have := hCf (y s)
      have : 0 ≤ CG := le_trans (norm_nonneg _) (hCG 0)
      nlinarith [abs_nonneg ((t : ℝ) - s)]))
  have hI : ‖∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)‖ ≤
      CG * |(t : ℝ) - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hCG _)
  calc ‖f (y t) - f (y s) - ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)‖
      ≤ ‖f (y t)‖ + ‖f (y s)‖ + ‖∫ u in (s : ℝ)..(t : ℝ),
          diffusionMatrixOperator a b f (y u.toNNReal)‖ := norm_sub_le_of_le
            (norm_sub_le _ _) le_rfl
    _ ≤ Cf + Cf + CG * |(t : ℝ) - s| := by linarith [hCf (y t), hCf (y s)]

lemma genPhi_measurable_version {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∃ Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ, Measurable Φ ∧
      ∀ y : ℝ≥0 → EuclideanSpace ℝ (Fin d), (∀ u, ContinuousWithinAt y (Set.Ici u) u) →
        (∀ T : ℝ≥0, BddAbove ((fun u => ‖y u‖) '' Set.Iic T)) →
        Φ y = genPhi a b f s t k q h y := by
  obtain ⟨F, hF, hFeq⟩ := path_integral_measurable (diffusionMatrixOperator a b f)
    (gen_continuous ha hb hf) s t
  refine ⟨fun y => (f (y t) - f (y s) - F y) * ∏ i, h i (y (q i)), ?_, fun y hy hb' => ?_⟩
  · refine Measurable.mul ?_ ?_
    · exact ((hf.continuous.measurable.comp (measurable_pi_apply t)).sub
        (hf.continuous.measurable.comp (measurable_pi_apply s))).sub hF
    · exact Finset.measurable_prod _ fun i _ =>
        (h i).continuous.measurable.comp (measurable_pi_apply _)
  · simp only [genPhi, hFeq y hy hb']

lemma genPhi_continuous_limit {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (yn : ℕ → ℝ≥0 → EuclideanSpace ℝ (Fin d)) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (hyn : ∀ n u, ContinuousWithinAt (yn n) (Set.Ici u) u)
    (hconv : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ T → ‖yn n u - y u‖ < ε) :
    Tendsto (fun n => genPhi a b f s t k q h (yn n)) atTop (𝓝 (genPhi a b f s t k q h y)) := by
  have hpt : ∀ u, Tendsto (fun n => yn n u) atTop (𝓝 (y u)) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hconv u ε hε] with n hn
    simpa using hn u le_rfl
  have hG := gen_continuous ha hb hf
  obtain ⟨CG, hCG⟩ := gen_bounded ha hb hf hfc
  have hI : Tendsto (fun n => ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
      (yn n u.toNNReal)) atTop
      (𝓝 (∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal))) := by
    simp only [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
    refine tendsto_integral_of_dominated_convergence (fun _ => CG) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun u => hCG _) (ae_of_all _ fun u => ?_)
    · exact (hG.measurable.comp ((measurable_of_rightCont (hyn n)).comp
        measurable_real_toNNReal)).aestronglyMeasurable
    · exact (hG.tendsto _).comp (hpt _)
  unfold genPhi
  refine Tendsto.mul (((hf.continuous.tendsto _).comp (hpt t)).sub
    ((hf.continuous.tendsto _).comp (hpt s)) |>.sub hI) ?_
  exact tendsto_finsetProd _ fun i _ => ((h i).continuous.tendsto _).comp (hpt (q i))

lemma genPhi_congr {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} {q : Fin k → ℝ≥0}
    (hq : ∀ i, q i ≤ s)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    {y y' : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hyy : ∀ u, u ≤ t → y u = y' u) :
    genPhi a b f s t k q h y = genPhi a b f s t k q h y' := by
  unfold genPhi
  rw [hyy t le_rfl, hyy s hst]
  have hI : ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal) =
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y' u.toNNReal) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu' : u ≤ t := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu; exact hu.2
    show diffusionMatrixOperator a b f (y u.toNNReal) = diffusionMatrixOperator a b f (y' u.toNNReal)
    rw [hyy]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    exact max_le hu' t.2
  have hP : ∏ i, h i (y (q i)) = ∏ i, h i (y' (q i)) :=
    Finset.prod_congr rfl (fun i _ => by rw [hyy (q i) ((hq i).trans hst)])
  rw [hI, hP]

end phi

end EthierKurtz.M1aux


open EthierKurtz EthierKurtz.M1aux

theorem solution {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ t, Measurable (Y t)) (hYcont : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (Y 0) Q = ν)
    (hmart : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0) :
    IsContinuousDiffusionLaw a b ν Q Y := by
  refine ⟨hYmeas, hYcont, h0, ?_⟩
  intro f hf hfc s t hst k r hr h hh
  obtain ⟨F, hF, hFeq⟩ := path_integral_measurable (diffusionMatrixOperator a b f)
    (gen_continuous ha hb hf) s t
  have hpathm : Measurable (fun w u => Y u w) := measurable_pi_lambda _ hYmeas
  set W : Λ → ℝ := fun w => f (Y t w) - f (Y s w) -
    ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w) with hWdef
  have hWeq : W = fun w => f (Y t w) - f (Y s w) - F (fun u => Y u w) := by
    funext w
    have hr' : ∀ u, ContinuousWithinAt (fun u => Y u w) (Set.Ici u) u :=
      fun u => (hYcont w).continuousAt.continuousWithinAt
    have hl' : ∀ u : ℝ≥0, 0 < u → ∃ x, Tendsto (fun u => Y u w) (𝓝[<] u) (𝓝 x) :=
      fun u _ => ⟨Y u w, (hYcont w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    simp only [hWdef, hFeq _ hr' (cadlag_bdd hr' hl')]
  have hWm : Measurable W := by
    rw [hWeq]
    exact ((hf.continuous.measurable.comp (hYmeas t)).sub
      (hf.continuous.measurable.comp (hYmeas s))).sub (hF.comp hpathm)
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨CG, hCG⟩ := gen_bounded ha hb hf hfc
  have hWb : ∀ w, ‖W w‖ ≤ Cf + Cf + CG * |(t : ℝ) - s| := by
    intro w
    have hI : ‖∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)‖ ≤
        CG * |(t : ℝ) - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hCG _)
    calc ‖W w‖ ≤ ‖f (Y t w)‖ + ‖f (Y s w)‖ + ‖∫ u in (s : ℝ)..(t : ℝ),
          diffusionMatrixOperator a b f (Y u.toNNReal w)‖ :=
          norm_sub_le_of_le (norm_sub_le _ _) le_rfl
      _ ≤ _ := by linarith [hCf (Y t w), hCf (Y s w)]
  set CW := Cf + Cf + CG * |(t : ℝ) - s|
  have hWi : Integrable W Q :=
    Integrable.mono' (integrable_const CW) hWm.aestronglyMeasurable (ae_of_all _ hWb)
  set V : Λ → (Fin k → EuclideanSpace ℝ (Fin d)) × Unit := fun w => (fun i => Y (r i) w, ())
  have hVm : Measurable V :=
    (measurable_pi_lambda _ fun i => hYmeas (r i)).prodMk measurable_const
  set gp : Λ → ℝ≥0 := fun w => (W w).toNNReal
  set gm : Λ → ℝ≥0 := fun w => (-W w).toNNReal
  have hgp : Measurable gp := hWm.real_toNNReal
  have hgm : Measurable gm := hWm.neg.real_toNNReal
  set ρp := Measure.map V (Q.withDensity fun w => (gp w : ℝ≥0∞))
  set ρm := Measure.map V (Q.withDensity fun w => (gm w : ℝ≥0∞))
  have hfinp : IsFiniteMeasure (Q.withDensity fun w => (gp w : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hfinm : IsFiniteMeasure (Q.withDensity fun w => (gm w : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal hWi.neg.hasFiniteIntegral
  have : IsFiniteMeasure ρp := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρm := Measure.isFiniteMeasure_map _ _
  have key : ∀ G : (Fin k → EuclideanSpace ℝ (Fin d)) × Unit → ℝ, Measurable G →
      (∃ C, ∀ p, ‖G p‖ ≤ C) →
      ∫ p, G p ∂ρp - ∫ p, G p ∂ρm = ∫ w, W w * G (V w) ∂Q := by
    intro G hG ⟨C, hC⟩
    rw [integral_map hVm.aemeasurable hG.aestronglyMeasurable,
      integral_map hVm.aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hgp, integral_withDensity_eq_integral_smul hgm]
    have hint : ∀ g : Λ → ℝ≥0, Measurable g → (∀ w, (g w : ℝ) ≤ CW) →
        Integrable (fun w => g w • G (V w)) Q := by
      intro g hg hgb
      refine Integrable.mono' (integrable_const (CW * C)) ?_ (ae_of_all _ fun w => ?_)
      · exact ((measurable_coe_nnreal_real.comp hg).smul (hG.comp hVm)).aestronglyMeasurable
      · rw [NNReal.smul_def, smul_eq_mul, norm_mul]
        have := hC (V w)
        have h1 : ‖(g w : ℝ)‖ ≤ CW := by
          rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact hgb w
        exact mul_le_mul h1 this (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    rw [← integral_sub (hint gp hgp (fun w => ?_)) (hint gm hgm (fun w => ?_))]
    · congr 1; funext w
      rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, ← sub_mul]
      congr 1
      simp only [gp, gm, Real.coe_toNNReal']
      exact max_zero_sub_max_neg_zero_eq_self (W w)
    · simp only [gp, Real.coe_toNNReal']
      exact max_le (le_trans (le_abs_self _) (by have := hWb w; rwa [Real.norm_eq_abs] at this))
        (le_trans (norm_nonneg _) (hWb w))
    · simp only [gm, Real.coe_toNNReal']
      exact max_le (le_trans (neg_le_abs _) (by have := hWb w; rwa [Real.norm_eq_abs] at this))
        (le_trans (norm_nonneg _) (hWb w))
  have hρ : ρp = ρm := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction (fun f' g => ?_)
    rw [← sub_eq_zero]
    rw [key (fun p => (∏ i, f' i (p.1 i)) * g p.2)
      ((Finset.measurable_prod _ fun i _ => (f' i).continuous.measurable.comp
        (measurable_pi_apply i |>.comp measurable_fst)).mul (g.continuous.measurable.comp
          measurable_snd))
      ⟨(∏ i, ‖f' i‖) * ‖g‖, fun p => by
        rw [norm_mul, norm_prod]
        exact mul_le_mul (Finset.prod_le_prod (fun i _ => norm_nonneg _)
          (fun i _ => (f' i).norm_coe_le_norm _)) (g.norm_coe_le_norm _) (norm_nonneg _)
          (Finset.prod_nonneg fun i _ => norm_nonneg _)⟩]
    have := hmart f hf hfc s t hst k r hr f'
    simp only [V]
    simp_rw [← mul_assoc]
    rw [integral_mul_const]
    rw [show (∫ w, W w * ∏ i, f' i (Y (r i) w) ∂Q) = 0 from this, zero_mul]
  have hfin := key (fun p => ∏ i, h i (p.1 i))
    (Finset.measurable_prod _ fun i _ => (hh i).1.comp (measurable_pi_apply i |>.comp measurable_fst))
    ⟨∏ i, |(hh i).2.choose|, fun p => by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ =>
        le_trans ((hh i).2.choose_spec _) (le_abs_self _))⟩
  rw [hρ, sub_self] at hfin
  exact hfin.symm
