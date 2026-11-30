-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.drift_of_fluid_limits_stable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:42.485933+00:00
-- url     : https://prove2.me/submissions/ad9ee9c9-5368-4c56-90db-5ffd1e1bcb22

import Theorems.hex_06.hex_28.Thm_BramsonQueueing_Fluid_proposition_4_12
import Theorems.hex_9f.hex_71.Thm_BramsonQueueing_Fluid_lemma_4_13
import Theorems.hex_03.hex_e7.Thm_BramsonQueueing_Fluid_proposition_4_14
import Theorems.hex_03.hex_78.Thm_BramsonQueueing_Fluid_Aux_primitive_good_ae
import Theorems.hex_81.hex_4e.Thm_BramsonQueueing_Fluid_Aux_pathwise_bounds
import Theorems.hex_06.hex_64.Thm_BramsonQueueing_Fluid_Aux_subcritical_of_fluid_limits_stable
import Theorems.hex_96.hex_d4.Thm_BramsonQueueing_Fluid_Aux_initial_service_cleared
import Theorems.hex_3c.hex_b3.Thm_BramsonQueueing_Fluid_Aux_moment_bound

namespace BQ3_DR
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma f_split (f b S H M : ℝ≥0∞) (hf : f ≤ b + S + H) (S' : ℝ≥0∞) (hS : S ≤ M + S') :
    f ≤ min f (b + M) + S' + H := by
  by_cases h : f ≤ b + M
  · rw [min_eq_left h]; exact le_trans le_self_add (le_trans le_self_add le_rfl) |>.trans
      (by rw [add_assoc])
  · push Not at h
    rw [min_eq_right h.le]
    calc f ≤ b + S + H := hf
      _ ≤ b + (M + S') + H := by gcongr
      _ = b + M + S' + H := by ring

lemma ind_split (G M : ℝ≥0∞) : G ≤ M + {ω : Unit | M ≤ G}.indicator (fun _ => G) () := by
  by_cases h : M ≤ G
  · rw [indicator_of_mem (show () ∈ {ω : Unit | M ≤ G} from h)]; exact le_add_self
  · push Not at h; exact le_trans h.le le_self_add

lemma ind_split' {Ω : Type*} (G : Ω → ℝ≥0∞) (M : ℝ≥0∞) (ω : Ω) :
    G ω ≤ M + {ω | M ≤ G ω}.indicator G ω := by
  by_cases h : M ≤ G ω
  · rw [indicator_of_mem (show ω ∈ {ω | M ≤ G ω} from h)]; exact le_add_self
  · push Not at h; exact le_trans h.le le_self_add

theorem ui_lemma {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (f : ℕ → Ω → ℝ≥0∞) (G : ℕ → ι → Ω → ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hf : ∀ n, AEMeasurable (f n) μ) (hGm : ∀ n i, Measurable (G n i))
    (hHm : ∀ n, Measurable (H n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, f n ω ≤ b + ∑ i, G n i ω + H n ω)
    (hG : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ i,
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ G n i ω}, G n i ω ∂μ ≤ ε)
    (hH : Tendsto (fun n => ∫⁻ ω, H n ω ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set m : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have h3m : (0 : ℝ≥0∞) < ε / 3 / (m + 1) :=
    ENNReal.div_pos h3.ne' (by simp [m])
  obtain ⟨M, hM⟩ := hG _ h3m
  set Mt : ℝ≥0∞ := b + m * (M : ℝ≥0∞)
  have hMt : Mt ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, ENNReal.mul_ne_top (by simp [m]) (by simp)⟩
  have hdct : Tendsto (fun n => ∫⁻ ω, min (f n ω) Mt ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n ω => min (f n ω) Mt) (f := fun _ => 0) (fun _ => Mt)
      (fun n => (hf n).min aemeasurable_const)
      (fun n => Filter.Eventually.of_forall fun ω => min_le_right _ _)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top hMt (measure_ne_top _ _))
      (by filter_upwards [hlim] with ω hω
          simpa using hω.min (tendsto_const_nhds (x := Mt)))
    simpa using this
  set I : ℕ → ι → Ω → ℝ≥0∞ := fun n i => {ω | (M : ℝ≥0∞) ≤ G n i ω}.indicator (G n i)
  have hIm : ∀ n i, Measurable (I n i) := fun n i =>
    (hGm n i).indicator (measurableSet_le measurable_const (hGm n i))
  filter_upwards [hdom, hM, (ENNReal.tendsto_nhds_zero.1 hdct) (ε / 3) h3,
    (ENNReal.tendsto_nhds_zero.1 hH) (ε / 3) h3] with n hdn hGn hdc hHn
  have hpt : ∀ᵐ ω ∂μ, f n ω ≤ min (f n ω) Mt + ∑ i, I n i ω + H n ω := by
    filter_upwards [hdn] with ω hω
    refine f_split _ _ _ _ _ hω _ ?_
    calc ∑ i, G n i ω ≤ ∑ i, ((M : ℝ≥0∞) + I n i ω) :=
          Finset.sum_le_sum fun i _ => ind_split' (G n i) _ ω
      _ = m * (M : ℝ≥0∞) + ∑ i, I n i ω := by
          rw [Finset.sum_add_distrib]; simp [m]
  have hIi : ∀ i, ∫⁻ ω, I n i ω ∂μ ≤ ε / 3 / (m + 1) := fun i => by
    simp only [I]
    rw [lintegral_indicator (measurableSet_le measurable_const (hGm n i))]
    exact hGn i
  calc ∫⁻ ω, f n ω ∂μ ≤ ∫⁻ ω, (min (f n ω) Mt + ∑ i, I n i ω + H n ω) ∂μ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ ω, min (f n ω) Mt ∂μ + ∑ i, ∫⁻ ω, I n i ω ∂μ + ∫⁻ ω, H n ω ∂μ := by
        rw [lintegral_add_right _ (hHm n)]
        rw [lintegral_add_left' ((hf n).min aemeasurable_const)]
        rw [lintegral_finsetSum _ fun i _ => hIm n i]
    _ ≤ ε / 3 + ∑ _i : ι, ε / 3 / (m + 1) + ε / 3 := by
        gcongr with i
        exact hIi i
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card ι : ℝ≥0∞) * (ε / 3 / (m + 1)) ≤ (m + 1) * (ε / 3 / (m + 1)) := by
              gcongr; exact le_self_add
          _ = ε / 3 := ENNReal.mul_div_cancel (by simp) (by simp [m])
    _ = ε := ENNReal.add_thirds ε

lemma lin_bound (S : ℕ → ℝ) (μ : ℝ) (h : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 μ))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |S n - μ * n| ≤ η * n + C := by
  have h1 : ∀ᶠ n : ℕ in atTop, |S n / n - μ| < η := by
    have := (Metric.tendsto_nhds.1 h) η hη
    simpa [Real.dist_eq] using this
  obtain ⟨n₁, hn₁⟩ := (h1.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨∑ n ∈ Finset.range n₁, |S n - μ * n|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hn : n < n₁
  · have := Finset.single_le_sum (f := fun n => |S n - μ * n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hn)
    have : 0 ≤ η * n := mul_nonneg hη.le hn0
    linarith
  · push Not at hn
    obtain ⟨h2, h3⟩ := hn₁ n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast h3
    have he : S n - μ * n = (S n / n - μ) * n := by field_simp
    rw [he, abs_mul, abs_of_pos hnpos]
    have : 0 ≤ ∑ n ∈ Finset.range n₁, |S n - μ * n| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith

lemma count_le (S : ℕ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (m : ℕ), S m ≤ t → ((m + 1 : ℕ) : ℝ) ≤ 2 * t / μ + C := by
  obtain ⟨C, hC0, hC⟩ := lin_bound S μ h (μ / 2) (by positivity)
  refine ⟨2 * C / μ + 1, by positivity, fun t m hm => ?_⟩
  have h1 := hC m
  have h2 : μ * m - S m ≤ μ / 2 * m + C := le_trans (neg_sub (S m) (μ * m) ▸ neg_le_abs _) h1
  push_cast
  have : (m : ℝ) ≤ 2 * t / μ + 2 * C / μ := by
    rw [← add_div, le_div_iff₀ hμ]; nlinarith
  linarith

end BQ3_DR

namespace BQ3_DR
open BramsonQueueing.Fluid MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma len_eq_sum {K : ℕ} (l : List (Fin K × ℝ≥0)) :
    l.length = ∑ k, (l.filter (fun a => a.1 = k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    rw [ih]
    have : ∀ k : Fin K, (if decide (a.1 = k) = true then (a :: l.filter (fun a => a.1 = k))
        else l.filter (fun a => a.1 = k)).length =
        (l.filter (fun a => a.1 = k)).length + if a.1 = k then 1 else 0 := by
      intro k; by_cases h : a.1 = k <;> simp [h]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

section rmax
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def rmax (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞)

noncomputable def rcount (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞)

lemma renewalSum_meas (r : PositiveIID Ω μ) (m : ℕ) : Measurable (renewalSum r m) := by
  unfold renewalSum
  exact Finset.measurable_sum _ fun i _ => r.measurable i

lemma rmax_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (rmax r t) := by
  unfold rmax
  refine Measurable.iSup fun m => ?_
  simp_rw [iSup_eq_if]
  exact Measurable.ite (measurableSet_le (renewalSum_meas r m) measurable_const)
    (r.measurable m).coe_nnreal_ennreal measurable_const

lemma rcount_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (rcount r t) := by
  unfold rcount
  refine Measurable.iSup fun m => ?_
  simp_rw [iSup_eq_if]
  exact Measurable.ite (measurableSet_le (renewalSum_meas r m) measurable_const)
    measurable_const measurable_const

lemma rmax_eq (r : PositiveIID Ω μ) (t : ℝ≥0) (ht : t ≠ 0) (ω : Ω) :
    rmax r t ω = renewalB2 r t ω * t := by
  unfold renewalB2 rmax
  rw [ENNReal.div_mul_cancel (by simpa using ht) (by simp)]

lemma rcount_eq (r : PositiveIID Ω μ) (t : ℝ≥0) (ht : t ≠ 0) (ω : Ω) :
    rcount r t ω = renewalB1 r t ω * t := by
  unfold renewalB1 rcount
  rw [ENNReal.div_mul_cancel (by simpa using ht) (by simp)]

lemma rcount_le (r : PositiveIID Ω μ) (ω : Ω) (hg : RenewalGood r ω) (hm : 0 < renewalMean r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, rcount r t ω ≤ ENNReal.ofReal (2 * t / renewalMean r + C) := by
  obtain ⟨C, hC0, hC⟩ := count_le (fun m => (renewalSum r m ω : ℝ)) _ hm hg
  refine ⟨C, hC0, fun t => ?_⟩
  unfold rcount
  refine iSup_le fun m => iSup_le fun hm' => ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hC t m (by exact_mod_cast hm'))

end rmax

lemma scaled_tendsto (g : ℝ≥0 → ℝ≥0∞) (hg : Tendsto g atTop (𝓝 0)) (a t : ℕ → ℝ≥0)
    (c : ℝ≥0) (ht : ∀ n, t n ≤ c * a n) (htt : Tendsto t atTop atTop) :
    Tendsto (fun n => g (t n) * t n / a n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => g (t n) * c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (hg.comp htt) (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    (fun n => ?_)
  rw [mul_div_assoc]
  gcongr
  by_cases ha : a n = 0
  · have : t n = 0 := by simpa [ha] using ht n
    simp [this]
  · exact ENNReal.div_le_of_le_mul (by exact_mod_cast ht n)

section net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma X_meas (n : HLNetwork d S Ω) (x : S) (t : ℝ≥0) : Measurable (n.process.X x t) :=
  (n.process.adapted x t).mono ((n.process.filtration x).le t) le_rfl

lemma kernel_meas (n : HLNetwork d S Ω) (t : ℝ≥0) :
    Measurable (fun y : S => n.process.transition t y) :=
  Measure.measurable_of_measurable_coe _ fun B hB =>
    (n.process.transition_measurable B hB).comp (measurable_const.prodMk measurable_id)

lemma trans_map (n : HLNetwork d S Ω) (t : ℝ≥0) (x : S) :
    n.process.transition t x = Measure.map (n.process.X x t) n.μ := by
  ext B hB
  rw [Measure.map_apply (X_meas n x t) hB, n.process.transition_law x t B hB, n.common_law]
  rfl

lemma trans_le (n : HLNetwork d S Ω) (y : S) (t : ℝ≥0) (f : S → ℝ≥0∞) :
    ∫⁻ z, f z ∂(n.process.transition t y) ≤ ∫⁻ ω, f (n.process.X y t ω) ∂n.μ := by
  rw [trans_map]; exact lintegral_map_le _ _

lemma ck_le (n : HLNetwork d S Ω) (x : S) (s t : ℝ≥0) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂(n.process.transition (s + t) x) ≤
      ∫⁻ ω, (∫⁻ y, f y ∂(n.process.transition t (n.process.X x s ω))) ∂n.μ := by
  have hb : n.process.transition (s + t) x =
      (n.process.transition s x).bind (fun y => n.process.transition t y) := by
    ext B hB
    rw [n.process.semigroup s t x B hB,
      Measure.bind_apply hB (kernel_meas n t).aemeasurable]
  rw [hb]
  refine (Measure.lintegral_bind_le _ _ _).trans ?_
  rw [trans_map]
  exact lintegral_map_le _ _

lemma size_eq (n : HLNetwork d S Ω) (y : S) :
    (n.size y : ℝ≥0∞) = n.zMass y + n.uMass y + n.vMass y := by
  simp only [HLNetwork.size, HLNetwork.zMass, HLNetwork.uMass, HLNetwork.vMass, stateSize]
  push_cast; rfl

lemma zMass_eq (n : HLNetwork d S Ω) (y : S) :
    (n.zMass y : ℝ) = ∑ k, (queueCount (n.states.coordinates y).1 k : ℝ) := by
  simp only [HLNetwork.zMass, queueCount]
  rw [NNReal.coe_natCast, len_eq_sum]; push_cast; rfl

lemma zMass_meas (n : HLNetwork d S Ω) : Measurable (fun y => (n.zMass y : ℝ≥0∞)) := by
  have : (fun y => (n.zMass y : ℝ≥0∞)) =
      fun y => ∑ k, ((queueCount (n.states.coordinates y).1 k : ℕ) : ℝ≥0∞) := by
    funext y
    simp only [HLNetwork.zMass, queueCount]
    rw [len_eq_sum]; push_cast; rfl
  rw [this]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_from_nat (f := fun m : ℕ => (m : ℝ≥0∞))).comp (n.states.measurable_z k)

lemma uMass_meas (n : HLNetwork d S Ω) : Measurable (fun y => (n.uMass y : ℝ≥0∞)) := by
  unfold HLNetwork.uMass
  exact (Finset.measurable_sum _ fun k _ => n.states.measurable_u k).coe_nnreal_ennreal

lemma vMass_meas (n : HLNetwork d S Ω) : Measurable (fun y => (n.vMass y : ℝ≥0∞)) := by
  unfold HLNetwork.vMass
  exact (Finset.measurable_sum _ fun k _ => n.states.measurable_v k).coe_nnreal_ennreal

lemma size_meas (n : HLNetwork d S Ω) : Measurable (fun y => (n.size y : ℝ≥0∞)) := by
  simp_rw [size_eq]
  exact ((zMass_meas n).add (uMass_meas n)).add (vMass_meas n)

end net
end BQ3_DR

namespace BQ3_DR
open BramsonQueueing.Fluid MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma adm_comp (n : HLNetwork d S Ω) (a : ℕ → ℝ≥0) (y : ℕ → S) (h : AdmissibleScaling n a y)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : AdmissibleScaling n (a ∘ φ) (y ∘ φ) := by
  obtain ⟨h1, h2, ⟨B, hB⟩, h4, h5⟩ := h
  have hφt := hφ.tendsto_atTop
  exact ⟨fun i => h1 _, h2.comp hφt, ⟨B, fun i => hB _⟩, h4.comp hφt, h5.comp hφt⟩

theorem fluid_step (n : HLNetwork d S Ω) (N : ℝ) (hN : 0 < N)
    (hS : ∀ q, IsFluidLimit n q → ∀ t : ℝ≥0, N * mass (q.Z 0) ≤ t → q.Z t = 0)
    (B c : ℝ≥0) (ω : Ω) (hω : PrimitiveGood n.primitives ω)
    (y : ℕ → S) (a : ℕ → ℝ≥0) (t : ℕ → ℝ≥0)
    (ha : ∀ i, 0 < a i) (hat : Tendsto a atTop atTop)
    (hjb : ∀ᶠ i in atTop, (n.zMass (y i) : ℝ) ≤ B * a i)
    (hu : Tendsto (fun i => (n.uMass (y i) : ℝ) / a i) atTop (𝓝 0))
    (hv : Tendsto (fun i => (n.vMass (y i) : ℝ) / a i) atTop (𝓝 0))
    (ht1 : ∀ i, N * B * a i ≤ t i) (ht2 : ∀ i, t i ≤ c * a i) :
    Tendsto (fun i => (n.zMass (n.process.X (y i) (t i) ω) : ℝ) / a i) atTop (𝓝 0) := by
  by_contra hcon
  rw [not_tendsto_iff_exists_frequently_notMem] at hcon
  obtain ⟨s, hs, hfr⟩ := hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (hfr.and_eventually hjb)
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hadm : AdmissibleScaling n (a ∘ φ) (y ∘ φ) := by
    refine ⟨fun i => ha _, hat.comp hφt, ⟨B, fun i => ?_⟩, hu.comp hφt, hv.comp hφt⟩
    simp only [Function.comp]
    rw [div_le_iff₀ (by exact_mod_cast ha _)]
    exact (hP i).2
  obtain ⟨r, hr, q, hq, -⟩ := (proposition_4_12 n).1 ω hω (a ∘ φ) (y ∘ φ) hadm
  have hfl : IsFluidLimit n q :=
    ⟨ω, hω, (a ∘ φ) ∘ r, (y ∘ φ) ∘ r, adm_comp n _ _ hadm r hr, hq⟩
  have hKpos : (0:ℝ) < (K:ℝ) + 1 := by positivity

  have hZ0path : ∀ (x : S) k, (n.path x ω).Z 0 k = (queueCount (n.states.coordinates x).1 k : ℝ) := by
    intro x k
    rw [((n.count_identification x ω hω 0 k)).2.2, n.initial x ω hω]

  have hZ0 : mass (q.Z 0) ≤ B := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨i₀, hi₀⟩ := hq 0 (η / ((K:ℝ) + 1)) (by positivity)
    have h1 := hi₀ i₀ le_rfl 0 le_rfl
    set m := φ (r i₀)
    have hb : ∀ k, |q.Z 0 k| ≤ (queueCount (n.states.coordinates (y m)).1 k : ℝ) / a m +
        η / ((K:ℝ) + 1) := by
      intro k
      have h2 := (h1.1 k).2.2.2
      simp only [scaleSix, Function.comp, mul_zero] at h2
      rw [hZ0path] at h2
      have hq0 : 0 ≤ (queueCount (n.states.coordinates (y m)).1 k : ℝ) / a m :=
        div_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
      rw [abs_lt] at h2
      rw [abs_le]; constructor <;> linarith
    calc mass (q.Z 0) = ∑ k, |q.Z 0 k| := rfl
      _ ≤ ∑ k, ((queueCount (n.states.coordinates (y m)).1 k : ℝ) / a m + η / ((K:ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ => hb k
      _ = (n.zMass (y m) : ℝ) / a m + (K : ℝ) * (η / ((K:ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← zMass_eq]; simp
      _ < B + η := by
          have h3 : (n.zMass (y m) : ℝ) / a m ≤ B := by
            rw [div_le_iff₀ (by exact_mod_cast ha _)]; exact (hP (r i₀)).2
          have h4 : (K : ℝ) * (η / ((K:ℝ) + 1)) < η := by
            rw [mul_div_assoc', div_lt_iff₀ hKpos]; nlinarith
          linarith
  obtain ⟨i₀, hi₀⟩ := hq c (ε / ((K:ℝ) + 1)) (by positivity)
  set m := φ (r i₀) with hm
  have ham : (0 : ℝ≥0) < a m := ha m
  set τ : ℝ≥0 := t m / a m
  have hτc : τ ≤ c := by
    simp only [τ]; rw [div_le_iff₀ ham]; exact ht2 m
  have hτN : N * mass (q.Z 0) ≤ τ := by
    have : N * (B : ℝ) ≤ (τ : ℝ) := by
      simp only [τ, NNReal.coe_div]
      rw [le_div_iff₀ (by exact_mod_cast ham)]; exact_mod_cast ht1 m
    exact le_trans (mul_le_mul_of_nonneg_left hZ0 hN.le) this
  have hLZ : q.Z τ = 0 := hS q hfl τ hτN
  have h1 := hi₀ i₀ le_rfl τ hτc
  have hat' : a m * τ = t m := by simp only [τ]; field_simp
  have hb : ∀ k, (queueCount (n.states.coordinates (n.process.X (y m) (t m) ω)).1 k : ℝ) / a m <
      ε / ((K:ℝ) + 1) := by
    intro k
    have h2 := (h1.1 k).2.2.2
    simp only [scaleSix, Function.comp, ← hm] at h2
    rw [hLZ, hat', (n.count_identification (y m) ω hω (t m) k).2.2] at h2
    simp only [Pi.zero_apply, sub_zero] at h2
    exact lt_of_le_of_lt (le_abs_self _) h2
  have hsum : (n.zMass (n.process.X (y m) (t m) ω) : ℝ) / a m < ε := by
    rw [zMass_eq, Finset.sum_div]
    calc _ ≤ ∑ _k : Fin K, ε / ((K:ℝ) + 1) := Finset.sum_le_sum fun k _ => (hb k).le
      _ = (K:ℝ) * (ε / ((K:ℝ) + 1)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hKpos]; nlinarith
  apply (hP (r i₀)).1
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
  exact hsum

end net
end BQ3_DR

namespace BQ3_DR
open BramsonQueueing.Fluid MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma ui_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0)
    (hc : c ≠ 0)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ G n ω}, G n ω ∂μ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ (c : ℝ≥0∞) * G n ω}, (c : ℝ≥0∞) * G n ω ∂μ ≤ ε := by
  intro ε hε
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  obtain ⟨M, hM⟩ := h (ε / c) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
  refine ⟨c * M, hM.mono fun n hn => ?_⟩
  have hs : {ω | ((c * M : ℝ≥0) : ℝ≥0∞) ≤ (c : ℝ≥0∞) * G n ω} = {ω | (M : ℝ≥0∞) ≤ G n ω} := by
    ext ω; simp only [mem_setOf_eq, ENNReal.coe_mul]
    exact ENNReal.mul_le_mul_iff_right hc' ENNReal.coe_ne_top
  rw [hs, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  calc (c : ℝ≥0∞) * _ ≤ c * (ε / c) := by gcongr
    _ = ε := ENNReal.mul_div_cancel hc' ENNReal.coe_ne_top

lemma tendsto_ennreal_div {x a : ℕ → ℝ≥0} (ha : ∀ i, a i ≠ 0)
    (h : Tendsto (fun i => (x i : ℝ) / a i) atTop (𝓝 0)) :
    Tendsto (fun i => (x i : ℝ≥0∞) / a i) atTop (𝓝 0) := by
  have e : ∀ i, (x i : ℝ≥0∞) / a i = ((x i / a i : ℝ≥0) : ℝ≥0∞) := fun i =>
    (ENNReal.coe_div (ha i)).symm
  simp_rw [e]
  rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
  rw [← NNReal.tendsto_coe]; simpa using h

section rm
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma B2_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (renewalB2 r t) :=
  (rmax_meas r t).div_const _

lemma int_rmax_div (r : PositiveIID Ω μ) (t a : ℝ≥0) (ht : t ≠ 0) :
    ∫⁻ ω, rmax r t ω / a ∂μ = (∫⁻ ω, renewalB2 r t ω ∂μ) * t / a := by
  simp_rw [rmax_eq r t ht, div_eq_mul_inv]
  rw [lintegral_mul_const _ ((B2_meas r t).mul_const _), lintegral_mul_const _ (B2_meas r t)]

lemma int_rmax_tendsto [IsProbabilityMeasure μ] (r : PositiveIID Ω μ) (a t : ℕ → ℝ≥0) (c : ℝ≥0)
    (ht0 : ∀ i, t i ≠ 0) (ht : ∀ i, t i ≤ c * a i) (htt : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ ω, rmax r (t i) ω / a i ∂μ) atTop (𝓝 0) := by
  simp_rw [int_rmax_div r _ _ (ht0 _)]
  exact scaled_tendsto _ (lemma_4_13 μ r).2.2 a t c ht htt

lemma rmax_tendsto (r : PositiveIID Ω μ) [IsProbabilityMeasure μ] (ω : Ω) (hg : RenewalGood r ω)
    (a t : ℕ → ℝ≥0) (c : ℝ≥0) (ht0 : ∀ i, t i ≠ 0) (ht : ∀ i, t i ≤ c * a i)
    (htt : Tendsto t atTop atTop) :
    Tendsto (fun i => rmax r (t i) ω / a i) atTop (𝓝 0) := by
  simp_rw [rmax_eq r _ (ht0 _)]
  exact scaled_tendsto _ ((lemma_4_13 μ r).2.1 ω hg) a t c ht htt

end rm

section net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma z_ui (n : HLNetwork d S Ω) (y : ℕ → S) (t : ℕ → ℝ≥0) (ht : ∀ i, 1 ≤ t i)
    (hsz : ∀ᶠ i in atTop, n.size (y i) ≤ t i) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ i in atTop,
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i},
        (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i ∂n.μ ≤ ε := by
  intro ε hε
  set ε' : ℝ≥0 := (min ε 1).toNNReal
  have hε' : 0 < ε' := by
    simp only [ε']
    exact ENNReal.toNNReal_pos (by simp [hε.ne']) (by simp)
  have hε'le : (ε' : ℝ≥0∞) ≤ ε := by
    simp only [ε']; rw [ENNReal.coe_toNNReal (by simp)]; exact min_le_left _ _
  obtain ⟨M₀, hM₀⟩ := (proposition_4_14 n).2.1 ε' hε'
  refine ⟨M₀, hsz.mono fun i hi => ?_⟩
  have h1 := hM₀ M₀ le_rfl (t i) (ht i) (y i) hi
  have ht0 : (t i : ℝ≥0∞) ≠ 0 := by
    have := ht i; simp only [ne_eq, ENNReal.coe_eq_zero]; exact (lt_of_lt_of_le one_pos this).ne'
  have hs : {ω | (M₀ : ℝ≥0∞) ≤ (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i} =
      {ω | M₀ * t i ≤ n.zMass (n.process.X (y i) (t i) ω)} := by
    ext ω; simp only [mem_setOf_eq]
    rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
  rw [hs]; exact h1.trans hε'le

lemma size_pt (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω) (y : S)
    (t : ℝ≥0) :
    (n.size (n.process.X y t ω) : ℝ≥0∞) ≤ (n.zMass (n.process.X y t ω) : ℝ≥0∞) +
      ((n.uMass y : ℝ≥0∞) + n.vMass y) +
      ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) t ω +
      ∑ k : Fin K, rmax (n.primitives.gamma k) t ω := by
  obtain ⟨-, hu, hu0, hv⟩ := Aux.pathwise_bounds n ω hω y t
  rw [size_eq]
  have hU : (n.uMass (n.process.X y t ω) : ℝ≥0∞) ≤ n.uMass y +
      ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) t ω := by
    simp only [HLNetwork.uMass, ENNReal.coe_finset_sum]
    rw [← Finset.sum_add_sum_compl d.external]
    have h0 : ∑ k ∈ d.externalᶜ,
        ((n.states.coordinates (n.process.X y t ω)).1.u k : ℝ≥0∞) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp [hu0 ⟨k, by simpa using hk⟩]
    rw [h0, add_zero, ← Finset.sum_coe_sort d.external]
    calc ∑ k : {k : Fin K // k ∈ d.external},
          ((n.states.coordinates (n.process.X y t ω)).1.u k : ℝ≥0∞)
        ≤ ∑ k : {k : Fin K // k ∈ d.external},
          (((n.states.coordinates y).1.u k : ℝ≥0∞) + rmax (n.primitives.xi k) t ω) := by
          refine Finset.sum_le_sum fun k _ => (hu k).trans ?_
          gcongr
          · exact_mod_cast tsub_le_self
          · exact le_rfl
      _ = ∑ k : {k : Fin K // k ∈ d.external}, ((n.states.coordinates y).1.u k : ℝ≥0∞) +
          ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) t ω :=
          Finset.sum_add_distrib
      _ ≤ _ := by
          gcongr
          rw [Finset.sum_coe_sort d.external (fun k => ((n.states.coordinates y).1.u k : ℝ≥0∞))]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hV : (n.vMass (n.process.X y t ω) : ℝ≥0∞) ≤ n.vMass y +
      ∑ k : Fin K, rmax (n.primitives.gamma k) t ω := by
    simp only [HLNetwork.vMass, ENNReal.coe_finset_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => (hv k).trans ?_
    gcongr
    · split_ifs <;> simp
    · exact le_rfl
  calc _ ≤ (n.zMass (n.process.X y t ω) : ℝ≥0∞) +
        ((n.uMass y : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) t ω) +
        (n.vMass y + ∑ k : Fin K, rmax (n.primitives.gamma k) t ω) := by gcongr
    _ = _ := by ring

theorem claimA (n : HLNetwork d S Ω) (N : ℝ) (hN : 0 < N)
    (hS : ∀ q, IsFluidLimit n q → ∀ t : ℝ≥0, N * mass (q.Z 0) ≤ t → q.Z t = 0)
    (B c : ℝ≥0) (hc : c ≠ 0) (y : ℕ → S) (a : ℕ → ℝ≥0) (t : ℕ → ℝ≥0)
    (ha : ∀ i, 1 ≤ a i) (hat : Tendsto a atTop atTop)
    (hjb : ∀ᶠ i in atTop, (n.zMass (y i) : ℝ) ≤ B * a i)
    (hu : Tendsto (fun i => (n.uMass (y i) : ℝ) / a i) atTop (𝓝 0))
    (hv : Tendsto (fun i => (n.vMass (y i) : ℝ) / a i) atTop (𝓝 0))
    (hsz : ∀ᶠ i in atTop, n.size (y i) ≤ t i) (ht0 : ∀ i, 1 ≤ t i)
    (htt : Tendsto t atTop atTop)
    (ht1 : ∀ i, N * B * a i ≤ t i) (ht2 : ∀ i, t i ≤ c * a i) :
    Tendsto (fun i => (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t i) (y i))) / a i)
      atTop (𝓝 0) := by
  have := n.primitives.probability
  have ha0 : ∀ i, (a i : ℝ≥0∞) ≠ 0 := fun i => by
    have := ha i; simp only [ne_eq, ENNReal.coe_eq_zero]; exact (lt_of_lt_of_le one_pos this).ne'
  have ha0' : ∀ i, a i ≠ 0 := fun i => by simpa using ha0 i
  have hat0 : ∀ i, (a i : ℝ≥0∞) ≠ ⊤ := fun i => ENNReal.coe_ne_top
  have ht0' : ∀ i, t i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (ht0 i)).ne'
  have hgood := Aux.primitive_good_ae n.primitives
  set Zf : ℕ → Ω → ℝ≥0∞ := fun i ω => (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / a i
  have hZm : ∀ i, Measurable (Zf i) := fun i =>
    ((zMass_meas n).comp (X_meas n _ _)).div_const _
  set R : ℕ → ℝ≥0∞ := fun i => ((n.uMass (y i) : ℝ≥0∞) + n.vMass (y i)) / a i
  set RX : ℕ → Ω → ℝ≥0∞ := fun i ω =>
    ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (t i) ω / a i
  set RV : ℕ → Ω → ℝ≥0∞ := fun i ω => ∑ k : Fin K, rmax (n.primitives.gamma k) (t i) ω / a i
  have hRXm : ∀ i, Measurable (RX i) := fun i =>
    Finset.measurable_sum _ fun k _ => (rmax_meas _ _).div_const _
  have hRVm : ∀ i, Measurable (RV i) := fun i =>
    Finset.measurable_sum _ fun k _ => (rmax_meas _ _).div_const _
  have hbound : ∀ i, (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t i) (y i))) / a i ≤
      ∫⁻ ω, Zf i ω ∂n.μ + R i + (∫⁻ ω, RX i ω ∂n.μ + ∫⁻ ω, RV i ω ∂n.μ) := by
    intro i
    calc (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t i) (y i))) / a i
        ≤ (∫⁻ ω, (n.size (n.process.X (y i) (t i) ω) : ℝ≥0∞) ∂n.μ) / a i := by
          gcongr; exact trans_le n _ _ _
      _ = ∫⁻ ω, (n.size (n.process.X (y i) (t i) ω) : ℝ≥0∞) / a i ∂n.μ := by
          simp_rw [div_eq_mul_inv]; rw [lintegral_mul_const' _ _ (by simpa using ha0 i)]
      _ ≤ ∫⁻ ω, (Zf i ω + R i + (RX i ω + RV i ω)) ∂n.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with ω hω
          have := size_pt n ω hω (y i) (t i)
          calc (n.size (n.process.X (y i) (t i) ω) : ℝ≥0∞) / a i
              ≤ ((n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) +
                ((n.uMass (y i) : ℝ≥0∞) + n.vMass (y i)) +
                ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (t i) ω +
                ∑ k : Fin K, rmax (n.primitives.gamma k) (t i) ω) / a i := by gcongr
            _ = _ := by
                have e : ∀ (A B C D x : ℝ≥0∞), (A + B + C + D) / x = A / x + B / x + (C / x + D / x) := by
                  intros; simp only [ENNReal.add_div]; ring
                simp only [Zf, R, RX, RV]
                rw [e]; simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by
          have e1 : ∫⁻ ω, (Zf i ω + R i + (RX i ω + RV i ω)) ∂n.μ =
              ∫⁻ ω, (Zf i ω + R i) ∂n.μ + ∫⁻ ω, (RX i ω + RV i ω) ∂n.μ :=
            lintegral_add_right _ ((hRXm i).add (hRVm i))
          have e2 : ∫⁻ ω, (RX i ω + RV i ω) ∂n.μ = ∫⁻ ω, RX i ω ∂n.μ + ∫⁻ ω, RV i ω ∂n.μ :=
            lintegral_add_right _ (hRVm i)
          have e3 : ∫⁻ ω, (Zf i ω + R i) ∂n.μ = ∫⁻ ω, Zf i ω ∂n.μ + ∫⁻ ω, R i ∂n.μ :=
            lintegral_add_left (hZm i) _
          rw [e1, e2, e3, lintegral_const, measure_univ, mul_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    hbound
  rw [show (0 : ℝ≥0∞) = 0 + 0 + (0 + 0) by simp]
  refine ((Tendsto.add ?_ ?_).add (Tendsto.add ?_ ?_))
  · 
    have hlim : ∀ᵐ ω ∂n.μ, Tendsto (fun i => Zf i ω) atTop (𝓝 0) := by
      filter_upwards [hgood] with ω hω
      exact tendsto_ennreal_div ha0' (fluid_step n N hN hS B c ω hω y a t
        (fun i => lt_of_lt_of_le one_pos (ha i)) hat hjb hu hv ht1 ht2)
    set G : ℕ → Unit → Ω → ℝ≥0∞ := fun i _ ω =>
      (c : ℝ≥0∞) * ((n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i)
    refine ui_lemma n.μ Zf G (fun _ _ => 0) 0 (by simp) (fun i => (hZm i).aemeasurable)
      (fun i _ => (((zMass_meas n).comp (X_meas n _ _)).div_const _).const_mul _)
      (fun _ => measurable_const) hlim ?_ ?_ (by simp)
    · refine Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_
      simp only [Zf, G, Finset.univ_unique, Finset.sum_singleton, zero_add, add_zero]
      refine ENNReal.div_le_of_le_mul ?_
      have htt' : (t i : ℝ≥0∞) ≠ 0 := by simpa using ht0' i
      calc (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞)
          = (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i * t i :=
            (ENNReal.div_mul_cancel htt' ENNReal.coe_ne_top).symm
        _ ≤ (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i * (c * a i) := by
            gcongr; exact_mod_cast ht2 i
        _ = _ := by ring
    · intro ε hε
      obtain ⟨M, hM⟩ := ui_scale n.μ (fun i ω => (n.zMass (n.process.X (y i) (t i) ω) : ℝ≥0∞) / t i)
        c hc (z_ui n y t ht0 hsz) ε hε
      exact ⟨M, hM.mono fun i hi _ => hi⟩
  · 
    have := (tendsto_ennreal_div ha0' hu).add (tendsto_ennreal_div ha0' hv)
    simp only [add_zero] at this
    simpa [R, ENNReal.add_div] using this
  · simp only [RX]
    rw [show (0 : ℝ≥0∞) = ∑ _k : {k : Fin K // k ∈ d.external}, 0 by simp]
    simp_rw [lintegral_finsetSum _ fun k _ => (rmax_meas _ _).div_const _]
    exact tendsto_finsetSum _ fun k _ => int_rmax_tendsto _ a t c ht0' ht2 htt
  · simp only [RV]
    rw [show (0 : ℝ≥0∞) = ∑ _k : Fin K, 0 by simp]
    simp_rw [lintegral_finsetSum _ fun k _ => (rmax_meas _ _).div_const _]
    exact tendsto_finsetSum _ fun k _ => int_rmax_tendsto _ a t c ht0' ht2 htt

end net
end BQ3_DR

namespace BQ3_DR
open BramsonQueueing.Fluid MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma real_of_ennreal_div {x a : ℕ → ℝ≥0} (ha : ∀ i, a i ≠ 0) (g : ℕ → ℝ≥0∞)
    (hle : ∀ᶠ i in atTop, (x i : ℝ≥0∞) / a i ≤ g i) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun i => (x i : ℝ) / a i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => (x i : ℝ≥0∞) / a i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => zero_le) hle
  have e : ∀ i, (x i : ℝ≥0∞) / a i = ((x i / a i : ℝ≥0) : ℝ≥0∞) := fun i =>
    (ENNReal.coe_div (ha i)).symm
  simp_rw [e] at h1
  rw [← ENNReal.coe_zero, ENNReal.tendsto_coe] at h1
  have := NNReal.tendsto_coe.2 h1
  simpa using this

section net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma u_pt (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω) (x : S)
    (s : ℝ≥0) (hs : n.size x ≤ s) :
    (n.uMass (n.process.X x s ω) : ℝ≥0∞) ≤
      ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) s ω := by
  obtain ⟨-, hu, hu0, -⟩ := Aux.pathwise_bounds n ω hω x s
  simp only [HLNetwork.uMass, ENNReal.coe_finset_sum]
  rw [← Finset.sum_add_sum_compl d.external]
  have h0 : ∑ k ∈ d.externalᶜ,
      ((n.states.coordinates (n.process.X x s ω)).1.u k : ℝ≥0∞) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [hu0 ⟨k, by simpa using hk⟩]
  rw [h0, add_zero, ← Finset.sum_coe_sort d.external]
  refine Finset.sum_le_sum fun k _ => (hu k).trans ?_
  have hk : (n.states.coordinates x).1.u k ≤ s := by
    refine le_trans ?_ hs
    simp only [HLNetwork.size, stateSize]
    refine le_trans ?_ (le_add_right le_add_self)
    exact Finset.single_le_sum (f := fun k => (n.states.coordinates x).1.u k)
      (fun _ _ => zero_le) (Finset.mem_univ _)
  rw [tsub_eq_zero_of_le hk]; simp only [ENNReal.coe_zero, zero_add]; exact le_rfl

lemma v_pt (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω) (x : S)
    (s : ℝ≥0) (hD : ∀ k, (n.path x ω).D s k = 0 → (n.states.coordinates x).1.v k = 0) :
    (n.vMass (n.process.X x s ω) : ℝ≥0∞) ≤
      ∑ k : Fin K, rmax (n.primitives.gamma k) s ω := by
  obtain ⟨-, -, -, hv⟩ := Aux.pathwise_bounds n ω hω x s
  simp only [HLNetwork.vMass, ENNReal.coe_finset_sum]
  refine Finset.sum_le_sum fun k _ => (hv k).trans ?_
  split_ifs with h
  · rw [hD k h]; simp only [ENNReal.coe_zero, zero_add]; exact le_rfl
  · simp only [zero_add]; exact le_rfl

theorem outer (n : HLNetwork d S Ω) (h : FluidLimitsStable n) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (x : ℕ → S) (a t : ℕ → ℝ≥0), (∀ i, 1 ≤ a i) →
      Tendsto a atTop atTop → (∀ i, n.size (x i) ≤ a i) → (∀ i, c * a i ≤ t i) →
      (∀ i, t i ≤ 2 * c * a i) →
      Tendsto (fun i => (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t i) (x i))) / a i)
        atTop (𝓝 0) := by
  have := n.primitives.probability
  have hsub := Aux.subcritical_of_fluid_limits_stable n h
  obtain ⟨c₁, hc₁, hclear⟩ := Aux.initial_service_cleared n hsub
  obtain ⟨N, hN, hS⟩ := h
  obtain ⟨bm, hbm, hmom⟩ := Aux.moment_bound n
  set αs : ℝ≥0 := (∑ k : {k : Fin K // k ∈ d.external}, d.alpha k).toNNReal
  set B : ℝ≥0 := 2 + 2 * c₁ * αs
  set d₀ : ℝ≥0 := max N.toNNReal 1 * (B + 1)
  set c : ℝ≥0 := c₁ + d₀ + 1
  have hB1 : (1 : ℝ≥0) ≤ B := by simp only [B]; exact le_trans (by norm_num) le_self_add
  have hd₀ : B + 1 ≤ d₀ := by simp only [d₀]; exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  refine ⟨c, by positivity, fun x a t ha hat hxa hct htc => ?_⟩
  have ha0 : ∀ i, a i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (ha i)).ne'
  have ha0' : ∀ i, (a i : ℝ≥0∞) ≠ 0 := fun i => by simpa using ha0 i
  set s : ℕ → ℝ≥0 := fun i => c₁ * a i
  set t' : ℕ → ℝ≥0 := fun i => t i - s i
  have hst : ∀ i, s i ≤ t i := fun i => le_trans
    (mul_le_mul_of_nonneg_right (by simp only [c]; exact le_trans le_self_add le_self_add)
      (by positivity)) (hct i)
  have htt' : ∀ i, t i = s i + t' i := fun i => (add_tsub_cancel_of_le (hst i)).symm
  have ht'lo : ∀ i, d₀ * a i ≤ t' i := fun i => by
    simp only [t']
    rw [le_tsub_iff_left (hst i)]
    calc s i + d₀ * a i = (c₁ + d₀) * a i := by simp only [s]; ring
      _ ≤ c * a i := mul_le_mul_of_nonneg_right le_self_add (by positivity)
      _ ≤ t i := hct i
  have ht'hi : ∀ i, t' i ≤ 2 * c * a i := fun i => le_trans tsub_le_self (htc i)
  have hs1 : ∀ i, 1 ≤ s i := fun i => one_le_mul hc₁ (ha i)
  have hs0 : ∀ i, s i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hs1 i)).ne'
  have hsle : ∀ i, s i ≤ c₁ * a i := fun i => le_rfl
  have hstt : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hat
    exact le_mul_of_one_le_left (by positivity) hc₁
  have ht'1 : ∀ i, 1 ≤ t' i := fun i => le_trans (one_le_mul (le_trans hB1 (le_trans le_self_add hd₀)) (ha i)) (ht'lo i)
  have ht'0 : ∀ i, t' i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (ht'1 i)).ne'
  have ht't : Tendsto t' atTop atTop := by
    refine tendsto_atTop_mono (fun i => le_trans ?_ (ht'lo i)) hat
    exact le_mul_of_one_le_left (by positivity) (le_trans hB1 (le_trans le_self_add hd₀))
  have hxs : ∀ i, n.size (x i) ≤ s i := fun i =>
    le_trans (hxa i) (le_mul_of_one_le_left (by positivity) hc₁)
  have hgood := Aux.primitive_good_ae n.primitives
  set Y : ℕ → Ω → S := fun i ω => n.process.X (x i) (s i) ω
  set f : ℕ → Ω → ℝ≥0∞ := fun i ω =>
    (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t' i) (Y i ω))) / a i

  have hred : ∀ i, (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t i) (x i))) / a i ≤
      ∫⁻ ω, f i ω ∂n.μ := by
    intro i
    rw [htt' i]
    calc _ ≤ (∫⁻ ω, (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t' i) (Y i ω))) ∂n.μ)
          / a i := by gcongr; exact ck_le n _ _ _ _
      _ = _ := by
          simp only [f]; simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (by simpa using ha0' i)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hred

  have hfm : ∀ i, Measurable (f i) := fun i =>
    ((Measure.measurable_lintegral (size_meas n)).comp
      ((kernel_meas n (t' i)).comp (X_meas n (x i) (s i)))).div_const _

  set H : ℕ → Ω → ℝ≥0∞ := fun i ω =>
    ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (s i) ω / a i +
    ∑ k : Fin K, rmax (n.primitives.gamma k) (s i) ω / a i
  have hHm : ∀ i, Measurable (H i) := fun i =>
    (Finset.measurable_sum _ fun k _ => (rmax_meas _ _).div_const _).add
      (Finset.measurable_sum _ fun k _ => (rmax_meas _ _).div_const _)
  have hH : Tendsto (fun i => ∫⁻ ω, H i ω ∂n.μ) atTop (𝓝 0) := by
    simp only [H]
    simp_rw [lintegral_add_left (Finset.measurable_sum _ fun k _ => (rmax_meas _ _).div_const _)]
    simp_rw [lintegral_finsetSum _ fun k _ => (rmax_meas _ _).div_const _]
    rw [show (0 : ℝ≥0∞) = ∑ _k : {k : Fin K // k ∈ d.external}, 0 + ∑ _k : Fin K, 0 by simp]
    exact (tendsto_finsetSum _ fun k _ => int_rmax_tendsto _ a s c₁ hs0 hsle hstt).add
      (tendsto_finsetSum _ fun k _ => int_rmax_tendsto _ a s c₁ hs0 hsle hstt)
  set G : ℕ → Unit → Ω → ℝ≥0∞ := fun i _ ω =>
    (c₁ : ℝ≥0∞) * ((n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / s i)
  set bb : ℝ≥0∞ := ENNReal.ofReal (bm * (2 * c + 1)) + 1
  refine ui_lemma n.μ f G H bb (by simp [bb]) (fun i => (hfm i).aemeasurable)
    (fun i _ => (((zMass_meas n).comp (X_meas n _ _)).div_const _).const_mul _) hHm
    ?_ ?_ ?_ hH
  · 
    filter_upwards [hgood] with ω hω
    obtain ⟨R₀, hR₀⟩ := hclear ω hω
    have hev : ∀ᶠ i in atTop, R₀ ≤ a i := hat.eventually_ge_atTop R₀

    have hD : ∀ᶠ i in atTop, ∀ k, (n.path (x i) ω).D (s i) k = 0 →
        (n.states.coordinates (x i)).1.v k = 0 := by
      filter_upwards [hev] with i hi k hk
      by_contra hne
      have hq : 0 < queueCount (n.states.coordinates (x i)).1 k := by
        rcases Nat.eq_zero_or_pos (queueCount (n.states.coordinates (x i)).1 k) with h0 | h0
        · exact absurd (((n.states.coordinates (x i)).2.2.2.1 k).1 h0).1 hne
        · exact h0
      have := hR₀ (a i) hi (x i) (hxa i) k hq
      simp only [s] at hk; rw [hk] at this; norm_num at this
    have hU : Tendsto (fun i => (n.uMass (Y i ω) : ℝ) / a i) atTop (𝓝 0) := by
      refine real_of_ennreal_div ha0
        (fun i => ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (s i) ω / a i)
        (Eventually.of_forall fun i => ?_) ?_
      · simp only [Y]
        rw [div_eq_mul_inv]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        gcongr; exact u_pt n ω hω (x i) (s i) (hxs i)
      · rw [show (0 : ℝ≥0∞) = ∑ _k : {k : Fin K // k ∈ d.external}, 0 by simp]
        exact tendsto_finsetSum _ fun k _ => rmax_tendsto _ ω (hω.1 k) a s c₁ hs0 hsle hstt
    have hV : Tendsto (fun i => (n.vMass (Y i ω) : ℝ) / a i) atTop (𝓝 0) := by
      refine real_of_ennreal_div ha0
        (fun i => ∑ k : Fin K, rmax (n.primitives.gamma k) (s i) ω / a i) (hD.mono fun i hi => ?_) ?_
      · simp only [Y]
        rw [div_eq_mul_inv]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        gcongr; exact v_pt n ω hω (x i) (s i) hi
      · rw [show (0 : ℝ≥0∞) = ∑ _k : Fin K, 0 by simp]
        exact tendsto_finsetSum _ fun k _ => rmax_tendsto _ ω (hω.2.1 k) a s c₁ hs0 hsle hstt
    have hJ : ∀ᶠ i in atTop, (n.zMass (Y i ω) : ℝ) ≤ B * a i := by
      have hmean : ∀ k : {k : Fin K // k ∈ d.external}, 0 < renewalMean (n.primitives.xi k) := by
        intro k; rw [n.primitives.xi_mean k]; exact one_div_pos.2 (d.alpha_pos k k.2)
      choose C hC0 hC using fun k : {k : Fin K // k ∈ d.external} =>
        rcount_le (n.primitives.xi k) ω (hω.1 k) (hmean k)
      have hev2 : ∀ᶠ i in atTop, (∑ k, C k : ℝ) ≤ a i := by
        filter_upwards [hat.eventually_ge_atTop (∑ k, C k).toNNReal] with i hi
        exact le_trans (Real.le_coe_toNNReal _) (by exact_mod_cast hi)
      filter_upwards [hev2] with i hi
      have h1 := (Aux.pathwise_bounds n ω hω (x i) (s i)).1
      have h2 : (n.zMass (Y i ω) : ℝ≥0∞) ≤ ENNReal.ofReal ((n.zMass (x i) : ℝ) +
          ∑ k : {k : Fin K // k ∈ d.external}, (2 * (s i : ℝ) / renewalMean (n.primitives.xi k) + C k)) := by
        refine h1.trans ?_
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by
            have := hmean k; have := hC0 k; positivity),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hmean k; have := hC0 k; positivity),
          ENNReal.ofReal_coe_nnreal]
        gcongr with k
        exact hC k (s i)
      have h3 := ENNReal.toReal_le_of_le_ofReal (by
        refine add_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun k _ => ?_)
        have := hmean k; have := hC0 k; positivity) h2
      rw [ENNReal.coe_toReal] at h3
      have hz : (n.zMass (x i) : ℝ) ≤ a i := by
        have : n.zMass (x i) ≤ n.size (x i) := by
          simp only [HLNetwork.zMass, HLNetwork.size, stateSize]
          exact le_trans le_self_add le_self_add
        exact_mod_cast le_trans this (hxa i)
      have hsum : ∑ k : {k : Fin K // k ∈ d.external},
          (2 * (s i : ℝ) / renewalMean (n.primitives.xi k) + C k) =
          2 * (c₁ : ℝ) * (a i) * (αs : ℝ) + ∑ k, C k := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [αs]
        rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun (k : {k : Fin K // k ∈ d.external}) _ =>
          (d.alpha_pos _ k.2).le),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [n.primitives.xi_mean k]
        have := d.alpha_pos k k.2
        simp only [s, NNReal.coe_mul]; field_simp
      simp only [B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
      nlinarith

    refine claimA n N hN hS B (2 * c) (by positivity) (fun i => Y i ω) a t' ha hat hJ hU hV
      ?_ ht'1 ht't (fun i => ?_) ht'hi
    · have hUV : ∀ᶠ i in atTop, (n.uMass (Y i ω) : ℝ) / a i + (n.vMass (Y i ω) : ℝ) / a i < 1 := by
        have := hU.add hV; rw [add_zero] at this
        exact this.eventually (gt_mem_nhds one_pos)
      filter_upwards [hJ, hUV] with i hi1 hi2
      have ha' : (0 : ℝ) < a i := by exact_mod_cast (lt_of_lt_of_le one_pos (ha i))
      rw [← add_div, div_lt_one ha'] at hi2
      have : (n.size (Y i ω) : ℝ) ≤ d₀ * a i := by
        have e : (n.size (Y i ω) : ℝ) = n.zMass (Y i ω) + n.uMass (Y i ω) + n.vMass (Y i ω) := by
          simp only [HLNetwork.size, HLNetwork.zMass, HLNetwork.uMass, HLNetwork.vMass, stateSize]
          push_cast; ring
        have hd' : (B : ℝ) + 1 ≤ d₀ := by exact_mod_cast hd₀
        rw [e]; nlinarith
      exact_mod_cast le_trans (by exact_mod_cast this) (ht'lo i)
    · have h1 : N * B * a i ≤ d₀ * a i := by
        have hN' : N ≤ (max N.toNNReal 1 : ℝ≥0) := by
          rw [NNReal.coe_max]; exact le_trans (Real.le_coe_toNNReal N) (le_max_left _ _)
        have hd : (d₀ : ℝ) = ((max N.toNNReal 1 : ℝ≥0) : ℝ) * ((B : ℝ) + 1) := by
          simp only [d₀, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
        rw [hd]
        have ha0 : (0:ℝ) ≤ a i := NNReal.coe_nonneg _
        have hB0 : (0:ℝ) ≤ B := NNReal.coe_nonneg _
        have hM0 : (0:ℝ) ≤ ((max N.toNNReal 1 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        have h2 : N * B ≤ ((max N.toNNReal 1 : ℝ≥0) : ℝ) * ((B : ℝ) + 1) :=
          mul_le_mul hN' (by linarith) hB0 hM0
        exact mul_le_mul_of_nonneg_right h2 ha0
      exact le_trans h1 (by exact_mod_cast ht'lo i)
  · 
    refine Eventually.of_forall fun i => ?_
    filter_upwards [hgood] with ω hω
    have hm := hmom (Y i ω) (t' i)
    simp only [ENNReal.ofReal_coe_nnreal] at hm
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity), ENNReal.ofReal_coe_nnreal] at hm
    have hpt := size_pt n ω hω (x i) (s i)
    have ha' : (0 : ℝ) < a i := by exact_mod_cast (lt_of_lt_of_le one_pos (ha i))
    have hb : ENNReal.ofReal (bm * ((t' i : ℝ) + 1)) / a i ≤ ENNReal.ofReal (bm * (2 * c + 1)) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := a i), ← ENNReal.ofReal_div_of_pos ha']
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ ha']
      have h1 : (t' i : ℝ) ≤ 2 * c * a i := by exact_mod_cast ht'hi i
      have h2 : (1 : ℝ) ≤ a i := by exact_mod_cast ha i
      nlinarith
    have hxa' : ((n.uMass (x i) : ℝ≥0∞) + n.vMass (x i)) / a i ≤ 1 := by
      rw [ENNReal.div_le_iff (ha0' i) ENNReal.coe_ne_top, one_mul]
      have : n.uMass (x i) + n.vMass (x i) ≤ n.size (x i) := by
        simp only [HLNetwork.uMass, HLNetwork.vMass, HLNetwork.size, stateSize]
        rw [add_assoc]; exact le_add_self
      exact_mod_cast le_trans this (hxa i)
    have hz : (n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / a i =
        (c₁ : ℝ≥0∞) * ((n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / s i) := by
      have hc0 : (c₁ : ℝ≥0∞) ≠ 0 := by simpa using (lt_of_lt_of_le one_pos hc₁).ne'
      simp only [s, ENNReal.coe_mul]
      rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.coe_ne_top]
    simp only [f, G, H, bb, Finset.univ_unique, Finset.sum_singleton]
    calc (∫⁻ z, (n.size z : ℝ≥0∞) ∂(n.process.transition (t' i) (Y i ω))) / a i
        ≤ ((n.size (Y i ω) : ℝ≥0∞) + ENNReal.ofReal (bm * ((t' i : ℝ) + 1))) / a i := by gcongr
      _ = (n.size (Y i ω) : ℝ≥0∞) / a i + ENNReal.ofReal (bm * ((t' i : ℝ) + 1)) / a i :=
          ENNReal.add_div
      _ ≤ ((n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) + ((n.uMass (x i) : ℝ≥0∞) + n.vMass (x i)) +
          ∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (s i) ω +
          ∑ k : Fin K, rmax (n.primitives.gamma k) (s i) ω) / a i +
          ENNReal.ofReal (bm * (2 * c + 1)) := by gcongr
      _ = (n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / a i +
          ((n.uMass (x i) : ℝ≥0∞) + n.vMass (x i)) / a i +
          (∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (s i) ω / a i +
          ∑ k : Fin K, rmax (n.primitives.gamma k) (s i) ω / a i) +
          ENNReal.ofReal (bm * (2 * c + 1)) := by
          congr 1
          have e : ∀ (A B C D x : ℝ≥0∞), (A + B + C + D) / x = A / x + B / x + (C / x + D / x) := by
            intros; simp only [ENNReal.add_div]; ring
          rw [e]; simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (c₁ : ℝ≥0∞) * ((n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / s i) + 1 +
          (∑ k : {k : Fin K // k ∈ d.external}, rmax (n.primitives.xi k) (s i) ω / a i +
          ∑ k : Fin K, rmax (n.primitives.gamma k) (s i) ω / a i) +
          ENNReal.ofReal (bm * (2 * c + 1)) := by rw [hz]; gcongr
      _ = _ := by ring
  · 
    intro ε hε
    obtain ⟨M, hM⟩ := ui_scale n.μ (fun i ω => (n.zMass (n.process.X (x i) (s i) ω) : ℝ≥0∞) / s i)
      c₁ (lt_of_lt_of_le one_pos hc₁).ne' (z_ui n x s hs1 (Eventually.of_forall hxs)) ε hε
    exact ⟨M, hM.mono fun i hi _ => hi⟩

end net
end BQ3_DR

open BramsonQueueing.Fluid MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (h : FluidLimitsStable n) :
    ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (n.size x : ℝ) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (n.size x : ℝ) κ₀) →
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (n.size x : ℝ) κ₀) := by
  obtain ⟨c, hc, hout⟩ := BQ3_DR.outer n h
  have key : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      (c : ℝ) * max (n.size x : ℝ) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * ((c : ℝ) * max (n.size x : ℝ) κ₀) →
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal ((1 - 1 / 2) * max (n.size x : ℝ) κ₀) := by
    by_contra hne
    push Not at hne
    choose x t hx1 hx2 hx3 using fun i : ℕ => hne ((i : ℝ) + 1) (by positivity)
    set a : ℕ → ℝ≥0 := fun i => max (n.size (x i)) ((i : ℝ≥0) + 1)
    have hac : ∀ i, (a i : ℝ) = max (n.size (x i) : ℝ) ((i : ℝ) + 1) := fun i => by
      simp [a, NNReal.coe_max]
    have ha1 : ∀ i, 1 ≤ a i := fun i => le_trans (by simp) (le_max_right _ _)
    have hat : Tendsto a atTop atTop := by
      exact tendsto_atTop_mono (fun i => le_trans le_self_add (le_max_right _ _))
        (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    have hxa : ∀ i, n.size (x i) ≤ a i := fun i => le_max_left _ _
    have hct : ∀ i, c * a i ≤ t i := fun i => by
      have := hx1 i; rw [← hac] at this; exact_mod_cast this
    have htc : ∀ i, t i ≤ 2 * c * a i := fun i => by
      have := hx2 i; rw [← hac] at this
      have : (t i : ℝ) ≤ 2 * c * a i := by linarith
      exact_mod_cast this
    have hlim := hout x a t ha1 hat hxa hct htc
    have hev := (ENNReal.tendsto_nhds_zero.1 hlim) (1 / 2) (by norm_num)
    obtain ⟨i, hi⟩ := hev.exists
    have h3 := hx3 i
    rw [← hac] at h3
    simp only [ENNReal.ofReal_coe_nnreal] at h3
    have ha0 : (a i : ℝ≥0∞) ≠ 0 := by
      have := ha1 i; simpa using (lt_of_lt_of_le one_pos this).ne'
    rw [ENNReal.div_le_iff ha0 ENNReal.coe_ne_top] at hi
    have : ENNReal.ofReal ((1 - 1 / 2) * (a i : ℝ)) = 1 / 2 * (a i : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
      congr 1; rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [this] at h3
    exact absurd hi (not_le.2 h3)
  obtain ⟨κ₀, hκ₀, hkey⟩ := key
  exact ⟨c, 1 / 2, κ₀, by exact_mod_cast hc, by norm_num, by norm_num, hκ₀, hkey⟩
