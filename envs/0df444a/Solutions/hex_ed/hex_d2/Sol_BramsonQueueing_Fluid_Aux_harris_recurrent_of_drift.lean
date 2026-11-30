-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.harris_recurrent_of_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:09.557728+00:00
-- url     : https://prove2.me/submissions/12ef3aa0-5ce1-4737-b404-53853bf6a969

import Definitions.hex_9b.hex_ec.Def_BramsonQueueing_Fluid_MarkovProcess

namespace BQ3_HR

open MeasureTheory Set Filter
open scoped ENNReal NNReal

structure MarkovFamily (S Ω : Type*) [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] where
  probability : Measure Ω
  probability_one : IsProbabilityMeasure probability
  path : S → ℝ≥0 → Ω → S
  transition : ℝ≥0 → S → Measure S
  filtration : S → ℝ≥0 → MeasurableSpace Ω
  filtration_le : ∀ x t, filtration x t ≤ ‹MeasurableSpace Ω›
  filtration_mono : ∀ x, Monotone (filtration x)
  filtration_right : ∀ x t, filtration x t = ⨅ (s : ℝ≥0) (_ : t < s), filtration x s
  filtration_complete : ∀ x t (N B : Set Ω), MeasurableSet N → probability N = 0 →
    B ⊆ N → @MeasurableSet Ω (filtration x t) B
  adapted : ∀ x t, @Measurable Ω S (filtration x t) _ (path x t)
  joint_path : ∀ x, Measurable (fun z : ℝ≥0 × Ω => path x z.1 z.2)
  starts : ∀ x, ∀ᵐ ω ∂probability, path x 0 ω = x
  right_paths : ∀ x, ∀ᵐ ω ∂probability, ∀ t,
    ContinuousWithinAt (fun s => path x s ω) (Ici t) t
  kernel_probability : ∀ t x, IsProbabilityMeasure (transition t x)
  kernel_measurable : ∀ B, MeasurableSet B →
    Measurable (fun z : ℝ≥0 × S => transition z.1 z.2 B)
  transition_law : ∀ t x, transition t x = Measure.map (path x t) probability
  semigroup : ∀ s t x B, MeasurableSet B →
    transition (s+t) x B = ∫⁻ y, transition t y B ∂transition s x
  strong_markov : ∀ x (τ : Ω → ℝ≥0),
    (∀ t, @MeasurableSet Ω (filtration x t) {ω | τ ω ≤ t}) →
    ∀ E : Set Ω,
    (∀ t, @MeasurableSet Ω (filtration x t) (E ∩ {ω | τ ω ≤ t})) →
    ∀ t B, MeasurableSet B →
      (∫⁻ ω in E, (B.indicator (fun _ => (1 : ℝ≥0∞))) (path x (τ ω + t) ω)
        ∂probability) =
      ∫⁻ ω in E, transition t (path x (τ ω) ω) B ∂probability

noncomputable def occupation {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω)
    (x : S) (B : Set S) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ici 0, B.indicator (fun _ => (1 : ℝ≥0∞))
    (F.path x (Real.toNNReal t) ω)

def HarrisRecurrent {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) : Prop :=
  ∃ φ : Measure S, φ ≠ 0 ∧ SigmaFinite φ ∧
    ∀ B, MeasurableSet B → 0 < φ B → ∀ x,
      ∀ᵐ ω ∂F.probability, occupation F x B ω = ⊤

def Invariant {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) (π : Measure S) : Prop :=
  SigmaFinite π ∧
    ∀ t B, MeasurableSet B → π B = ∫⁻ x, F.transition t x B ∂π

def PositiveHarris {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) : Prop :=
  HarrisRecurrent F ∧ ∃ π : Measure S, IsProbabilityMeasure π ∧ Invariant F π

def Petite {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) (A : Set S) : Prop :=
  A.Nonempty ∧ MeasurableSet A ∧
    ∃ a : Measure ℝ≥0, IsProbabilityMeasure a ∧ a {0} = 0 ∧
      ∃ ν : Measure S, ν ≠ 0 ∧ ∀ x ∈ A, ∀ B, MeasurableSet B →
        ν B ≤ ∫⁻ t, F.transition t x B ∂a

def UniformlySmall {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω)
    (A : Set S) (s₁ s₂ : ℝ≥0) : Prop :=
  A.Nonempty ∧ MeasurableSet A ∧ 0 < s₁ ∧ s₁ < s₂ ∧
    ∃ ν : Measure S, ν ≠ 0 ∧ ∀ x ∈ A, ∀ t ∈ Icc s₁ s₂,
      ∀ B, MeasurableSet B → ν B ≤ F.transition t x B

end BQ3_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace BQ4_HR

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

noncomputable def kern (F : MarkovFamily S Ω) : ProbabilityTheory.Kernel (ℝ≥0 × S) S where
  toFun z := F.transition z.1 z.2
  measurable' := Measure.measurable_of_measurable_coe _ F.kernel_measurable

lemma kern_apply (F : MarkovFamily S Ω) (z : ℝ≥0 × S) : kern F z = F.transition z.1 z.2 := rfl

lemma measurable_transition (F : MarkovFamily S Ω) {α : Type*} [MeasurableSpace α]
    {g : α → ℝ≥0} {Y : α → S} (hg : Measurable g) (hY : Measurable Y) :
    Measurable (fun a => F.transition (g a) (Y a)) :=
  (kern F).measurable.comp (hg.prodMk hY)

lemma measurable_transition_apply (F : MarkovFamily S Ω) {α : Type*} [MeasurableSpace α]
    {g : α → ℝ≥0} {Y : α → S} (hg : Measurable g) (hY : Measurable Y) {B : Set S}
    (hB : MeasurableSet B) :
    Measurable (fun a => F.transition (g a) (Y a) B) :=
  (F.kernel_measurable B hB).comp (hg.prodMk hY)

lemma measurable_path_comp (F : MarkovFamily S Ω) (x : S) {α : Type*} [MeasurableSpace α]
    {g : α → ℝ≥0} {w : α → Ω} (hg : Measurable g) (hw : Measurable w) :
    Measurable (fun a => F.path x (g a) (w a)) :=
  (F.joint_path x).comp (hg.prodMk hw)

structure CST (F : MarkovFamily S Ω) (x : S) where
  τ : Ω → ℝ≥0
  countable : (range τ).Countable
  meas : ∀ v, MeasurableSet[F.filtration x v] {ω | τ ω = v}

variable {F : MarkovFamily S Ω} {x : S}

namespace CST

def sigma (T : CST F x) : MeasurableSpace Ω where
  MeasurableSet' E := ∀ v, MeasurableSet[F.filtration x v] (E ∩ {ω | T.τ ω = v})
  measurableSet_empty v := by simp
  measurableSet_compl E hE v := by
    have : Eᶜ ∩ {ω | T.τ ω = v} = {ω | T.τ ω = v} \ (E ∩ {ω | T.τ ω = v}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, mem_setOf_eq]; tauto
    rw [this]; exact (T.meas v).diff (hE v)
  measurableSet_iUnion f hf v := by
    rw [iUnion_inter]; exact MeasurableSet.iUnion fun i => hf i v

lemma meas_sigma (T : CST F x) {E : Set Ω} (hE : MeasurableSet[T.sigma] E) (v : ℝ≥0) :
    MeasurableSet[F.filtration x v] (E ∩ {ω | T.τ ω = v}) := hE v

lemma meas0 (T : CST F x) (v : ℝ≥0) : MeasurableSet {ω | T.τ ω = v} :=
  F.filtration_le x v _ (T.meas v)

lemma decomp (T : CST F x) (E : Set Ω) : E = ⋃ v ∈ range T.τ, E ∩ {ω | T.τ ω = v} := by
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_range, mem_setOf_eq, exists_prop]
  constructor
  · intro h; exact ⟨_, ⟨ω, rfl⟩, h, rfl⟩
  · rintro ⟨v, -, h, -⟩; exact h

lemma sigma_le (T : CST F x) : T.sigma ≤ ‹MeasurableSpace Ω› := fun E hE => by
  rw [T.decomp E]
  exact MeasurableSet.biUnion T.countable fun v _ => F.filtration_le x v _ (hE v)

lemma le_set (T : CST F x) {E : Set Ω} (hE : MeasurableSet[T.sigma] E) (t : ℝ≥0) :
    MeasurableSet[F.filtration x t] (E ∩ {ω | T.τ ω ≤ t}) := by
  have : E ∩ {ω | T.τ ω ≤ t} = ⋃ v ∈ range T.τ ∩ Iic t, E ∩ {ω | T.τ ω = v} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_range, mem_setOf_eq, mem_Iic, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨⟨ω, rfl⟩, h2⟩, h1, rfl⟩
    · rintro ⟨v, ⟨-, hv⟩, h, rfl⟩; exact ⟨h, hv⟩
  rw [this]
  exact MeasurableSet.biUnion (T.countable.mono inter_subset_left)
    fun v hv => F.filtration_mono x hv.2 _ (hE v)

lemma stopping (T : CST F x) (t : ℝ≥0) : MeasurableSet[F.filtration x t] {ω | T.τ ω ≤ t} := by
  have := T.le_set (E := univ) MeasurableSet.univ t
  simpa using this

lemma measurable_τ_sigma (T : CST F x) : Measurable[T.sigma] T.τ := by
  intro A _
  show ∀ v, _
  intro v
  by_cases hv : v ∈ A
  · have : T.τ ⁻¹' A ∩ {ω | T.τ ω = v} = {ω | T.τ ω = v} := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, and_iff_right_iff_imp]
      intro h; rw [h]; exact hv
    rw [this]; exact T.meas v
  · have : T.τ ⁻¹' A ∩ {ω | T.τ ω = v} = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro h h'; rw [h'] at h; exact hv h
    rw [this]; exact @MeasurableSet.empty _ (F.filtration x v)

lemma measurable_τ (T : CST F x) : Measurable T.τ :=
  T.measurable_τ_sigma.mono T.sigma_le le_rfl

lemma measurable_path_sigma (T : CST F x) : Measurable[T.sigma] (fun ω => F.path x (T.τ ω) ω) := by
  intro A hA
  show ∀ v, _
  intro v
  have : (fun ω => F.path x (T.τ ω) ω) ⁻¹' A ∩ {ω | T.τ ω = v} =
      (F.path x v) ⁻¹' A ∩ {ω | T.τ ω = v} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rw [h2]; exact h1
  rw [this]; exact (F.adapted x v hA).inter (T.meas v)

lemma measurable_path (T : CST F x) : Measurable (fun ω => F.path x (T.τ ω) ω) :=
  T.measurable_path_sigma.mono T.sigma_le le_rfl

lemma sigma_mono (T T' : CST F x) (h : ∀ ω, T.τ ω ≤ T'.τ ω) : T.sigma ≤ T'.sigma := by
  intro E hE
  show ∀ v, _
  intro v
  have : E ∩ {ω | T'.τ ω = v} =
      ⋃ w ∈ range T.τ ∩ Iic v, (E ∩ {ω | T.τ ω = w}) ∩ {ω | T'.τ ω = v} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_range, mem_setOf_eq, mem_Iic, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨⟨ω, rfl⟩, h2 ▸ h ω⟩, ⟨h1, rfl⟩, h2⟩
    · rintro ⟨w, -, ⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [this]
  exact MeasurableSet.biUnion (T.countable.mono inter_subset_left)
    fun w hw => (F.filtration_mono x hw.2 _ (hE w)).inter (T'.meas v)

def zero (F : MarkovFamily S Ω) (x : S) : CST F x where
  τ := fun _ => 0
  countable := (countable_singleton 0).mono range_const_subset
  meas v := by
    by_cases hv : (0 : ℝ≥0) = v
    · simp [hv]
    · simp [hv]

def addRand (T : CST F x) (f : Ω → ℝ≥0) (hf : Measurable[T.sigma] f)
    (hfc : (range f).Countable) : CST F x where
  τ := fun ω => T.τ ω + f ω
  countable := by
    refine (T.countable.image2 hfc (· + ·)).mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, _, ⟨ω, rfl⟩, rfl⟩
  meas v := by
    have : {ω | T.τ ω + f ω = v} =
        ⋃ w ∈ range T.τ, ⋃ w' ∈ range f ∩ {w' | w + w' = v},
          ({ω | f ω = w'} ∩ {ω | T.τ ω = w}) := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_range, exists_prop]
      constructor
      · intro h; exact ⟨_, ⟨ω, rfl⟩, _, ⟨⟨ω, rfl⟩, h⟩, rfl, rfl⟩
      · rintro ⟨w, -, w', ⟨-, hw⟩, h1, h2⟩; rw [h1, h2]; exact hw
    rw [this]
    refine MeasurableSet.biUnion T.countable fun w _ => ?_
    refine MeasurableSet.biUnion (hfc.mono inter_subset_left) fun w' hw' => ?_
    have hle : w ≤ v := by rw [← hw'.2]; exact le_self_add
    exact F.filtration_mono x hle _ (hf (measurableSet_singleton w') w)

lemma addRand_τ (T : CST F x) (f : Ω → ℝ≥0) (hf) (hfc) (ω : Ω) :
    (T.addRand f hf hfc).τ ω = T.τ ω + f ω := rfl

def addConst (T : CST F x) (t : ℝ≥0) : CST F x :=
  T.addRand (fun _ => t) measurable_const ((countable_singleton t).mono range_const_subset)

lemma addConst_τ (T : CST F x) (t : ℝ≥0) (ω : Ω) : (T.addConst t).τ ω = T.τ ω + t := rfl

lemma sm_measure (T : CST F x) {E : Set Ω} (hE : MeasurableSet[T.sigma] E) (t : ℝ≥0) :
    Measure.map (fun ω => F.path x (T.τ ω + t) ω) (F.probability.restrict E) =
      Measure.bind (F.probability.restrict E)
        (fun ω => F.transition t (F.path x (T.τ ω) ω)) := by
  have hX : Measurable (fun ω => F.path x (T.τ ω + t) ω) :=
    measurable_path_comp F x (T.measurable_τ.add_const t) measurable_id
  have hK : Measurable (fun ω => F.transition t (F.path x (T.τ ω) ω)) :=
    measurable_transition F measurable_const T.measurable_path
  ext B hB
  rw [Measure.map_apply hX hB, Measure.bind_apply hB hK.aemeasurable]
  have := F.strong_markov x T.τ T.stopping E (fun s => T.le_set hE s) t B hB
  rw [← this, ← lintegral_indicator_one (hX hB)]
  rfl

lemma sm_lintegral (T : CST F x) {E : Set Ω} (hE : MeasurableSet[T.sigma] E) (t : ℝ≥0)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (F.path x (T.τ ω + t) ω) ∂F.probability =
      ∫⁻ ω in E, ∫⁻ y, f y ∂(F.transition t (F.path x (T.τ ω) ω)) ∂F.probability := by
  have hX : Measurable (fun ω => F.path x (T.τ ω + t) ω) :=
    measurable_path_comp F x (T.measurable_τ.add_const t) measurable_id
  have hK : Measurable (fun ω => F.transition t (F.path x (T.τ ω) ω)) :=
    measurable_transition F measurable_const T.measurable_path
  rw [← lintegral_map hf hX, T.sm_measure hE t, Measure.lintegral_bind hK.aemeasurable
    hf.aemeasurable]

lemma sm_rand (T : CST F x) {E : Set Ω} (hE : MeasurableSet[T.sigma] E)
    (ρ : Ω → ℝ≥0) (hρ : Measurable[T.sigma] ρ) (hρc : (range ρ).Countable)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (F.path x (T.τ ω + ρ ω) ω) ∂F.probability =
      ∫⁻ ω in E, ∫⁻ y, f y ∂(F.transition (ρ ω) (F.path x (T.τ ω) ω)) ∂F.probability := by
  have hE' : E = ⋃ v ∈ range ρ, E ∩ ρ ⁻¹' {v} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_range, mem_preimage, mem_singleton_iff,
      exists_prop]
    constructor
    · intro h; exact ⟨_, ⟨ω, rfl⟩, h, rfl⟩
    · rintro ⟨v, -, h, -⟩; exact h
  have hEv : ∀ v, MeasurableSet[T.sigma] (E ∩ ρ ⁻¹' {v}) :=
    fun v => hE.inter (hρ (measurableSet_singleton v))
  have hEv0 : ∀ v, MeasurableSet (E ∩ ρ ⁻¹' {v}) := fun v => T.sigma_le _ (hEv v)
  have hdisj : (range ρ).PairwiseDisjoint (fun v => E ∩ ρ ⁻¹' {v}) := by
    intro v _ w _ hvw
    refine Set.disjoint_left.2 fun ω h1 h2 => hvw ?_
    have a := h1.2; have b := h2.2
    simp only [mem_preimage, mem_singleton_iff] at a b
    rw [← a, ← b]
  rw [hE', lintegral_biUnion hρc (fun v _ => hEv0 v) hdisj,
    lintegral_biUnion hρc (fun v _ => hEv0 v) hdisj]
  refine tsum_congr fun v => ?_
  have e1 : ∫⁻ ω in E ∩ ρ ⁻¹' {v.1}, f (F.path x (T.τ ω + ρ ω) ω) ∂F.probability =
      ∫⁻ ω in E ∩ ρ ⁻¹' {v.1}, f (F.path x (T.τ ω + v.1) ω) ∂F.probability := by
    refine setLIntegral_congr_fun (hEv0 v) fun ω hω => ?_
    have a := hω.2; simp only [mem_preimage, mem_singleton_iff] at a; rw [a]
  have e2 : ∫⁻ ω in E ∩ ρ ⁻¹' {v.1}, ∫⁻ y, f y ∂(F.transition (ρ ω) (F.path x (T.τ ω) ω))
        ∂F.probability =
      ∫⁻ ω in E ∩ ρ ⁻¹' {v.1}, ∫⁻ y, f y ∂(F.transition v.1 (F.path x (T.τ ω) ω))
        ∂F.probability := by
    refine setLIntegral_congr_fun (hEv0 v) fun ω hω => ?_
    have a := hω.2; simp only [mem_preimage, mem_singleton_iff] at a; rw [a]
  rw [e1, e2, T.sm_lintegral (hEv v) v.1 hf]

end CST

end BQ4_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

lemma measurable_V (F : MarkovFamily S Ω) (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite F {x | V x ≤ κ}) : Measurable V := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : 0 < a
  · exact (hp a ha).2.1
  by_cases ha' : a < 0
  · have : V ⁻¹' Iic a = ∅ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [hV0 y]
    rw [this]; exact MeasurableSet.empty
  have ha0 : a = 0 := by linarith
  subst ha0
  have : V ⁻¹' Iic 0 = ⋂ n : ℕ, {y | V y ≤ 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_setOf_eq]
    constructor
    · intro h n; exact h.trans (by positivity)
    · intro h
      by_contra hy
      push Not at hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      linarith [h n]
  rw [this]
  exact MeasurableSet.iInter fun n => (hp _ (by positivity)).2.1

noncomputable def hstep (c κ₀ : ℝ) : ℝ≥0 := Real.toNNReal (c * κ₀)

noncomputable def gidx (V : S → ℝ) (c κ₀ : ℝ) (y : S) : ℕ := ⌈c * max (V y) κ₀ / (c * κ₀)⌉₊

noncomputable def gstep (V : S → ℝ) (c κ₀ : ℝ) (y : S) : ℝ≥0 :=
  (gidx V c κ₀ y : ℝ≥0) * hstep c κ₀

lemma gstep_measurable {V : S → ℝ} (hV : Measurable V) (c κ₀ : ℝ) :
    Measurable (gstep V c κ₀) := by
  have h1 : Measurable (gidx V c κ₀) :=
    (((hV.max measurable_const).const_mul c).div_const _).nat_ceil
  exact ((measurable_from_nat (f := (Nat.cast : ℕ → ℝ≥0))).comp h1).mul_const _

lemma gstep_bounds (V : S → ℝ) {c κ₀ : ℝ} (hc : 0 < c) (hκ : 0 < κ₀) (y : S) :
    c * max (V y) κ₀ ≤ (gstep V c κ₀ y : ℝ) ∧ (gstep V c κ₀ y : ℝ) ≤ 2 * (c * max (V y) κ₀)
    ∧ ((hstep c κ₀ : ℝ≥0) : ℝ) ≤ (gstep V c κ₀ y : ℝ) := by
  have hh : ((hstep c κ₀ : ℝ≥0) : ℝ) = c * κ₀ := by
    simp only [hstep, Real.coe_toNNReal', max_eq_left (mul_pos hc hκ).le]
  have hpos : 0 < c * κ₀ := mul_pos hc hκ
  have hm : κ₀ ≤ max (V y) κ₀ := le_max_right _ _
  have hcm : c * κ₀ ≤ c * max (V y) κ₀ := mul_le_mul_of_nonneg_left hm hc.le
  have hg : (gstep V c κ₀ y : ℝ) = (gidx V c κ₀ y : ℝ) * (c * κ₀) := by
    simp only [gstep, NNReal.coe_mul, NNReal.coe_natCast, hh]
  have h1 : c * max (V y) κ₀ / (c * κ₀) ≤ (gidx V c κ₀ y : ℝ) := Nat.le_ceil _
  have h2 : (gidx V c κ₀ y : ℝ) < c * max (V y) κ₀ / (c * κ₀) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hpos.le)
  have e1 : c * max (V y) κ₀ ≤ (gidx V c κ₀ y : ℝ) * (c * κ₀) := by
    rwa [div_le_iff₀ hpos] at h1
  have e2 : (gidx V c κ₀ y : ℝ) * (c * κ₀) < c * max (V y) κ₀ + c * κ₀ := by
    have := mul_lt_mul_of_pos_right h2 hpos
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]; exact e1
  · rw [hg]; linarith
  · rw [hg, hh]; linarith

lemma gstep_mem_range (V : S → ℝ) (c κ₀ : ℝ) (y : S) :
    gstep V c κ₀ y ∈ range (fun k : ℕ => (k : ℝ≥0) * hstep c κ₀) := ⟨_, rfl⟩

variable {F : MarkovFamily S Ω} {x : S}

noncomputable def sig (F : MarkovFamily S Ω) (x : S) (V : S → ℝ) (hV : Measurable V)
    (c κ₀ : ℝ) : ℕ → CST F x
  | 0 => CST.zero F x
  | n + 1 => (sig F x V hV c κ₀ n).addRand
      (fun ω => gstep V c κ₀ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω))
      ((gstep_measurable hV c κ₀).comp (sig F x V hV c κ₀ n).measurable_path_sigma)
      ((countable_range (fun k : ℕ => (k : ℝ≥0) * hstep c κ₀)).mono
        (by rintro _ ⟨ω, rfl⟩; exact gstep_mem_range V c κ₀ _))

section sigma
variable (F) (x) {V : S → ℝ} (hV : Measurable V) (c κ₀ : ℝ)

lemma sig_zero (ω : Ω) : (sig F x V hV c κ₀ 0).τ ω = 0 := rfl

lemma sig_succ (n : ℕ) (ω : Ω) : (sig F x V hV c κ₀ (n + 1)).τ ω =
    (sig F x V hV c κ₀ n).τ ω + gstep V c κ₀ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω) := rfl

noncomputable def Y (n : ℕ) (ω : Ω) : S := F.path x ((sig F x V hV c κ₀ n).τ ω) ω

lemma sig_grid (n : ℕ) (ω : Ω) : ∃ k : ℕ, (sig F x V hV c κ₀ n).τ ω = (k : ℝ≥0) * hstep c κ₀ := by
  induction n with
  | zero => exact ⟨0, by simp [sig_zero]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + gidx V c κ₀ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω), ?_⟩
    rw [sig_succ, hk, gstep]; push_cast; ring

lemma sig_mono_succ {c κ₀ : ℝ} (n : ℕ) (ω : Ω) :
    (sig F x V hV c κ₀ n).τ ω ≤ (sig F x V hV c κ₀ (n + 1)).τ ω := by
  rw [sig_succ]; exact le_self_add

lemma sig_spacing {c κ₀ : ℝ} (hc : 0 < c) (hκ : 0 < κ₀) (n k : ℕ) (ω : Ω) :
    (sig F x V hV c κ₀ n).τ ω + (k : ℝ≥0) * hstep c κ₀ ≤ (sig F x V hV c κ₀ (n + k)).τ ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, sig_succ]
    have h3 := (gstep_bounds V hc hκ (F.path x ((sig F x V hV c κ₀ (n + k)).τ ω) ω)).2.2
    have h3' : hstep c κ₀ ≤ gstep V c κ₀ (F.path x ((sig F x V hV c κ₀ (n + k)).τ ω) ω) := h3
    calc (sig F x V hV c κ₀ n).τ ω + ((k + 1 : ℕ) : ℝ≥0) * hstep c κ₀
        = ((sig F x V hV c κ₀ n).τ ω + (k : ℝ≥0) * hstep c κ₀) + hstep c κ₀ := by
          push_cast; ring
      _ ≤ _ := add_le_add ih h3'

lemma sig_mono {c κ₀ : ℝ} {n m : ℕ} (h : n ≤ m) (ω : Ω) :
    (sig F x V hV c κ₀ n).τ ω ≤ (sig F x V hV c κ₀ m).τ ω := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (sig_mono_succ F x hV m ω)

lemma sigma_sig_mono {n m : ℕ} (h : n ≤ m) :
    (sig F x V hV c κ₀ n).sigma ≤ (sig F x V hV c κ₀ m).sigma :=
  CST.sigma_mono _ _ (sig_mono F x hV h)

lemma Y_measurable_sigma (n : ℕ) : Measurable[(sig F x V hV c κ₀ n).sigma] (Y F x hV c κ₀ n) :=
  (sig F x V hV c κ₀ n).measurable_path_sigma

lemma Y_measurable (n : ℕ) : Measurable (Y F x hV c κ₀ n) :=
  (sig F x V hV c κ₀ n).measurable_path

end sigma

section drift
variable {V : S → ℝ} (hV : Measurable V) {c ε κ₀ : ℝ}
  (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ₀)
  (hdrift : ∀ x (t : ℝ≥0),
           c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
           ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))
include hc hκ hdrift

lemma drift_step (n : ℕ) {E : Set Ω} (hE : MeasurableSet[(sig F x V hV c κ₀ n).sigma] E) :
    ∫⁻ ω in E, ENNReal.ofReal (V (Y F x hV c κ₀ (n + 1) ω)) ∂F.probability ≤
      ∫⁻ ω in E, ENNReal.ofReal ((1 - ε) * max (V (Y F x hV c κ₀ n ω)) κ₀) ∂F.probability := by
  have hρ : Measurable[(sig F x V hV c κ₀ n).sigma]
      (fun ω => gstep V c κ₀ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω)) :=
    (gstep_measurable hV c κ₀).comp (sig F x V hV c κ₀ n).measurable_path_sigma
  have hρc : (range (fun ω => gstep V c κ₀ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω))).Countable :=
    (countable_range (fun k : ℕ => (k : ℝ≥0) * hstep c κ₀)).mono
        (by rintro _ ⟨ω, rfl⟩; exact gstep_mem_range V c κ₀ _)
  have := (sig F x V hV c κ₀ n).sm_rand hE _ hρ hρc (f := fun y => ENNReal.ofReal (V y))
    (ENNReal.measurable_ofReal.comp hV)
  simp only [Y, sig_succ]
  rw [this]
  refine lintegral_mono fun ω => ?_
  have hb := gstep_bounds V hc hκ (F.path x ((sig F x V hV c κ₀ n).τ ω) ω)
  exact hdrift _ _ hb.1 hb.2.1

end drift

section recurrence
variable {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {c ε κ₀ : ℝ}
  (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ₀)
  (hdrift : ∀ x (t : ℝ≥0),
           c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
           ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))
include hc hκ hdrift hV0 hε hε1

lemma lint_W_finite (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ n ω)) ∂F.probability < ⊤ := by
  have := F.probability_one
  induction n with
  | zero =>
    have h0 : ∀ᵐ ω ∂F.probability, ENNReal.ofReal (V (Y F x hV c κ₀ 0 ω)) = ENNReal.ofReal (V x) := by
      filter_upwards [F.starts x] with ω hω
      simp only [Y, sig_zero]; rw [hω]
    rw [lintegral_congr_ae h0, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  | succ n ih =>
    calc ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ (n + 1) ω)) ∂F.probability
        = ∫⁻ ω in univ, ENNReal.ofReal (V (Y F x hV c κ₀ (n + 1) ω)) ∂F.probability := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ ω in univ, ENNReal.ofReal ((1 - ε) * max (V (Y F x hV c κ₀ n ω)) κ₀) ∂F.probability :=
          drift_step hV hc hκ hdrift n MeasurableSet.univ
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (V (Y F x hV c κ₀ n ω)) + ENNReal.ofReal κ₀) ∂F.probability := by
          rw [Measure.restrict_univ]
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_add (hV0 _) hκ.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : max (V (Y F x hV c κ₀ n ω)) κ₀ ≤ V (Y F x hV c κ₀ n ω) + κ₀ :=
            max_le (by linarith) (by linarith [hV0 (Y F x hV c κ₀ n ω)])
          have h2 : 0 ≤ max (V (Y F x hV c κ₀ n ω)) κ₀ := le_max_of_le_right hκ.le
          nlinarith
      _ = ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ n ω)) ∂F.probability + ENNReal.ofReal κ₀ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ih, ENNReal.ofReal_lt_top⟩

omit hc hκ hdrift hV0 hε hε1 in

def Aset (F : MarkovFamily S Ω) (x : S) (hV : Measurable V) (c κ₀ : ℝ) (m k : ℕ) : Set Ω :=
  {ω | ∀ j, m ≤ j → j ≤ m + k → κ₀ < V (Y F x hV c κ₀ j ω)}

omit hc hκ hdrift hV0 hε hε1 in
lemma Aset_meas (m k : ℕ) :
    MeasurableSet[(sig F x V hV c κ₀ (m + k)).sigma] (Aset F x hV c κ₀ m k) := by
  have : Aset F x hV c κ₀ m k =
      ⋂ (j : ℕ) (_ : m ≤ j) (_ : j ≤ m + k), (Y F x hV c κ₀ j) ⁻¹' {y | κ₀ < V y} := by
    ext ω; simp [Aset]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hj =>
    sigma_sig_mono F x hV c κ₀ hj _
      (Y_measurable_sigma F x hV c κ₀ j (measurableSet_lt measurable_const hV))

lemma Aset_decay (m k : ℕ) :
    ∫⁻ ω in Aset F x hV c κ₀ m k, ENNReal.ofReal (V (Y F x hV c κ₀ (m + k) ω)) ∂F.probability ≤
      ENNReal.ofReal (1 - ε) ^ k *
        ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ m ω)) ∂F.probability := by
  induction k with
  | zero => simpa using setLIntegral_le_lintegral _ _
  | succ k ih =>
    have hsub : Aset F x hV c κ₀ m (k + 1) ⊆ Aset F x hV c κ₀ m k := by
      intro ω hω j hj1 hj2; exact hω j hj1 (by omega)
    have hW : Measurable (fun ω => ENNReal.ofReal (V (Y F x hV c κ₀ (m + k) ω))) :=
      ENNReal.measurable_ofReal.comp (hV.comp (Y_measurable F x hV c κ₀ _))
    calc ∫⁻ ω in Aset F x hV c κ₀ m (k + 1), ENNReal.ofReal (V (Y F x hV c κ₀ (m + (k + 1)) ω))
          ∂F.probability
        ≤ ∫⁻ ω in Aset F x hV c κ₀ m k, ENNReal.ofReal (V (Y F x hV c κ₀ (m + k + 1) ω))
          ∂F.probability := lintegral_mono_set hsub
      _ ≤ ∫⁻ ω in Aset F x hV c κ₀ m k,
            ENNReal.ofReal ((1 - ε) * max (V (Y F x hV c κ₀ (m + k) ω)) κ₀) ∂F.probability :=
          drift_step hV hc hκ hdrift (m + k) (Aset_meas hV m k)
      _ = ∫⁻ ω in Aset F x hV c κ₀ m k,
            ENNReal.ofReal (1 - ε) * ENNReal.ofReal (V (Y F x hV c κ₀ (m + k) ω)) ∂F.probability := by
          refine setLIntegral_congr_fun (CST.sigma_le _ _ (Aset_meas hV m k)) fun ω hω => ?_
          have := hω (m + k) (by omega) le_rfl
          rw [max_eq_left this.le, ENNReal.ofReal_mul (by linarith)]
      _ = ENNReal.ofReal (1 - ε) * ∫⁻ ω in Aset F x hV c κ₀ m k,
            ENNReal.ofReal (V (Y F x hV c κ₀ (m + k) ω)) ∂F.probability :=
          lintegral_const_mul _ hW
      _ ≤ ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 - ε) ^ k *
            ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ m ω)) ∂F.probability) := by gcongr
      _ = _ := by ring

lemma recurrent_visits :
    ∀ᵐ ω ∂F.probability, ∀ m, ∃ j, m ≤ j ∧ V (Y F x hV c κ₀ j ω) ≤ κ₀ := by
  rw [ae_all_iff]
  intro m
  have hA : ∀ k, ENNReal.ofReal κ₀ * F.probability (⋂ k, Aset F x hV c κ₀ m k) ≤
      ENNReal.ofReal (1 - ε) ^ k *
        ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ m ω)) ∂F.probability := by
    intro k
    refine le_trans ?_ (Aset_decay hV hV0 hc hε hε1 hκ hdrift m k)
    calc ENNReal.ofReal κ₀ * F.probability (⋂ k, Aset F x hV c κ₀ m k)
        ≤ ENNReal.ofReal κ₀ * F.probability (Aset F x hV c κ₀ m k) :=
          by gcongr; exact iInter_subset _ k
      _ = ∫⁻ ω in Aset F x hV c κ₀ m k, ENNReal.ofReal κ₀ ∂F.probability := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ _ := by
          refine setLIntegral_mono' (CST.sigma_le _ _ (Aset_meas hV m k)) fun ω hω => ?_
          exact ENNReal.ofReal_le_ofReal (hω (m + k) (by omega) le_rfl).le
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - ε) ^ k *
      ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ m ω)) ∂F.probability) atTop (nhds 0) := by
    have h1 : ENNReal.ofReal (1 - ε) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
      (b := ∫⁻ ω, ENNReal.ofReal (V (Y F x hV c κ₀ m ω)) ∂F.probability)
      (Or.inr (lint_W_finite hV hV0 hc hε hε1 hκ hdrift m).ne)
    simpa using this
  have h0 : ENNReal.ofReal κ₀ * F.probability (⋂ k, Aset F x hV c κ₀ m k) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hA) bot_le
  have h0' : F.probability (⋂ k, Aset F x hV c κ₀ m k) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 hκ).ne'
    · exact h
  rw [ae_iff]
  refine measure_mono_null ?_ h0'
  intro ω hω
  simp only [mem_setOf_eq, not_exists, not_and, not_le] at hω
  simp only [mem_iInter, Aset, mem_setOf_eq]
  intro k j hj _
  exact hω j hj

end recurrence

end BQ4_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

lemma shift_lint (g : ℝ → ℝ≥0∞) {A : Set ℝ} (hA : MeasurableSet A) (d : ℝ) :
    ∫⁻ u in A, g (u + d) = ∫⁻ t in (fun t => t - d) ⁻¹' A, g t := by
  rw [← lintegral_indicator hA, ← lintegral_indicator (measurable_sub_const d hA),
    ← lintegral_add_right_eq_self (((fun t => t - d) ⁻¹' A).indicator g) d]
  congr 1; ext u
  have e : (u + d ∈ (fun t => t - d) ⁻¹' A) ↔ u ∈ A := by
    rw [mem_preimage, add_sub_cancel_right]
  by_cases h : u ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (e.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (e.1 h'))]

lemma shift_Ico (g : ℝ → ℝ≥0∞) (a b d : ℝ) :
    ∫⁻ u in Ico a b, g (u + d) = ∫⁻ t in Ico (a + d) (b + d), g t := by
  rw [shift_lint g measurableSet_Ico d]
  have : (fun t => t - d) ⁻¹' Ico a b = Ico (a + d) (b + d) := by
    ext t; simp only [mem_preimage, mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [this]

lemma shift_Icc (g : ℝ → ℝ≥0∞) (a b d : ℝ) :
    ∫⁻ u in Icc a b, g (u + d) = ∫⁻ t in Icc (a + d) (b + d), g t := by
  rw [shift_lint g measurableSet_Icc d]
  have : (fun t => t - d) ⁻¹' Icc a b = Icc (a + d) (b + d) := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [this]

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

noncomputable def phi (F : MarkovFamily S Ω) (ν : Measure S) : Measure S :=
  Measure.bind ((volume.restrict (Icc (0 : ℝ) 1)).prod ν)
    (fun z => F.transition (Real.toNNReal z.1) z.2)

lemma phi_meas (F : MarkovFamily S Ω) :
    Measurable (fun z : ℝ × S => F.transition (Real.toNNReal z.1) z.2) :=
  measurable_transition F (measurable_real_toNNReal.comp measurable_fst) measurable_snd

lemma phi_apply (F : MarkovFamily S Ω) (ν : Measure S) [SFinite ν] {B : Set S}
    (hB : MeasurableSet B) :
    phi F ν B = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y, F.transition (Real.toNNReal s) y B ∂ν := by
  rw [phi, Measure.bind_apply hB (phi_meas F).aemeasurable,
    lintegral_prod (fun z : ℝ × S => F.transition (Real.toNNReal z.1) z.2 B)
      ((Measure.measurable_coe hB).comp (phi_meas F)).aemeasurable]

lemma petite_fun (F : MarkovFamily S Ω) (ν : Measure S) (a : Measure ℝ≥0) (y0 : S)
    (hν : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, F.transition t y0 B ∂a)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂ν ≤ ∫⁻ t, ∫⁻ y, f y ∂(F.transition t y0) ∂a := by
  have hm : Measurable (fun t : ℝ≥0 => F.transition t y0) :=
    measurable_transition F measurable_id measurable_const
  have hle : ν ≤ a.bind (fun t => F.transition t y0) := Measure.le_iff.2 fun s hs => by
    rw [Measure.bind_apply hs hm.aemeasurable]; exact hν s hs
  calc ∫⁻ y, f y ∂ν ≤ ∫⁻ y, f y ∂(a.bind (fun t => F.transition t y0)) := lintegral_mono' hle le_rfl
    _ = _ := Measure.lintegral_bind hm.aemeasurable hf.aemeasurable

lemma nu_univ_le (F : MarkovFamily S Ω) (ν : Measure S) (a : Measure ℝ≥0)
    [IsProbabilityMeasure a] (y0 : S)
    (hν : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, F.transition t y0 B ∂a) : ν univ ≤ 1 := by
  refine (hν univ MeasurableSet.univ).trans (le_of_eq ?_)
  have : ∀ t, F.transition t y0 univ = 1 := fun t => by
    have := F.kernel_probability t y0; exact measure_univ
  simp [this]

lemma phi_bound (F : MarkovFamily S Ω) (ν : Measure S) [SFinite ν] (a : Measure ℝ≥0)
    [IsProbabilityMeasure a] (y0 : S)
    (hν : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, F.transition t y0 B ∂a)
    {B : Set S} (hB : MeasurableSet B) (T : ℝ≥0) :
    phi F ν B ≤ (∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y0 B)
      + a (Ioi T) := by
  have hkB := F.kernel_measurable B hB
  rw [phi_apply F ν hB]
  have hj : Measurable (fun p : ℝ × ℝ≥0 => F.transition (p.2 + Real.toNNReal p.1) y0 B) :=
    hkB.comp ((measurable_snd.add (measurable_real_toNNReal.comp measurable_fst)).prodMk
      measurable_const)
  calc ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y, F.transition (Real.toNNReal s) y B ∂ν
      ≤ ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t, F.transition (t + Real.toNNReal s) y0 B ∂a := by
        refine lintegral_mono fun s => ?_
        refine (petite_fun F ν a y0 hν (f := fun y => F.transition (Real.toNNReal s) y B)
          (hkB.comp (measurable_const.prodMk measurable_id))).trans (le_of_eq ?_)
        exact lintegral_congr fun t => (F.semigroup t (Real.toNNReal s) y0 B hB).symm
    _ = ∫⁻ t, (∫⁻ s in Icc (0 : ℝ) 1, F.transition (t + Real.toNNReal s) y0 B) ∂a :=
        lintegral_lintegral_swap hj.aemeasurable
    _ ≤ ∫⁻ t, ((∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y0 B)
          + (Ioi T).indicator 1 t) ∂a := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ≤ T
        · have e1 : ∫⁻ s in Icc (0 : ℝ) 1, F.transition (t + Real.toNNReal s) y0 B =
              ∫⁻ s in Icc (0 : ℝ) 1, F.transition (Real.toNNReal (s + t)) y0 B := by
            refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
            have : t + Real.toNNReal s = Real.toNNReal (s + t) := by
              apply NNReal.eq
              rw [NNReal.coe_add, Real.coe_toNNReal _ hs.1,
                Real.coe_toNNReal _ (by linarith [hs.1, t.2])]
              ring
            rw [this]
          rw [e1, shift_Icc (fun r => F.transition (Real.toNNReal r) y0 B)]
          refine le_trans (lintegral_mono_set ?_) le_self_add
          intro r hr
          have ht' : (t : ℝ) ≤ T := ht
          exact ⟨by linarith [hr.1, t.2], by linarith [hr.2]⟩
        · rw [indicator_of_mem (show t ∈ Ioi T from lt_of_not_ge ht)]
          refine le_trans ?_ le_add_self
          calc ∫⁻ s in Icc (0 : ℝ) 1, F.transition (t + Real.toNNReal s) y0 B
              ≤ ∫⁻ s in Icc (0 : ℝ) 1, 1 := lintegral_mono fun s => by
                have := F.kernel_probability (t + Real.toNNReal s) y0; exact prob_le_one
            _ = 1 := by simp
    _ = (∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y0 B) + a (Ioi T) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one measurableSet_Ioi]

lemma phi_univ (F : MarkovFamily S Ω) (ν : Measure S) [SFinite ν] :
    phi F ν univ = ν univ := by
  rw [phi_apply F ν MeasurableSet.univ]
  have : ∀ s y, F.transition (Real.toNNReal s) y univ = 1 := fun s y => by
    have := F.kernel_probability (Real.toNNReal s) y; exact measure_univ
  simp [this]

lemma exists_T (a : Measure ℝ≥0) [IsProbabilityMeasure a] {e : ℝ≥0∞} (he : 0 < e) :
    ∃ T : ℝ≥0, a (Ioi T) < e := by
  have h := tendsto_measure_iInter_atTop (μ := a) (s := fun n : ℕ => Ioi (n : ℝ≥0))
    (fun n => measurableSet_Ioi.nullMeasurableSet)
    (fun n m hnm => Ioi_subset_Ioi (by exact_mod_cast hnm)) ⟨0, measure_ne_top _ _⟩
  have he0 : (⋂ n : ℕ, Ioi (n : ℝ≥0)) = ∅ := by
    ext t; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge t; exact ⟨n, hn⟩
  rw [he0, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds he)).exists
  exact ⟨n, hn⟩

end BQ4_HR

open MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

section BC
variable {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ k, ℱ k ≤ m0) (hmono : Monotone ℱ)
  (s : ℕ → Set Ω) (hs : ∀ k, MeasurableSet[ℱ (k + 1)] (s k))
  (r : ℕ → Ω → ℝ≥0∞) (hr : ∀ k, Measurable[ℱ k] (r k))
  (hcond : ∀ k E, MeasurableSet[ℱ k] E → ∫⁻ ω in E, r k ω ∂P ≤ P (E ∩ s k))

include hle hr hcond in
lemma bc_fun (k : ℕ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[ℱ k] Z) :
    ∫⁻ ω, Z ω * r k ω ∂P ≤ ∫⁻ ω in s k, Z ω ∂P := by
  have hrk : Measurable (r k) := (hr k).mono (hle k) le_rfl
  refine @Measurable.ennreal_induction Ω (ℱ k)
    (fun Z => ∫⁻ ω, Z ω * r k ω ∂P ≤ ∫⁻ ω in s k, Z ω ∂P) ?_ ?_ ?_ Z hZ
  · intro c A hA
    have hA0 : MeasurableSet A := hle k _ hA
    calc ∫⁻ ω, A.indicator (fun _ => c) ω * r k ω ∂P
        = ∫⁻ ω, A.indicator (fun ω => c * r k ω) ω ∂P := by
          congr 1; ext ω; rw [indicator_mul_left]
      _ = c * ∫⁻ ω in A, r k ω ∂P := by
          rw [lintegral_indicator hA0, lintegral_const_mul _ hrk]
      _ ≤ c * P (A ∩ s k) := by gcongr; exact hcond k A hA
      _ = ∫⁻ ω in s k, A.indicator (fun _ => c) ω ∂P := by
          rw [lintegral_indicator_const hA0, Measure.restrict_apply hA0]
  · intro f g _ hf hg ihf ihg
    have hf0 : Measurable f := hf.mono (hle k) le_rfl
    have hg0 : Measurable g := hg.mono (hle k) le_rfl
    calc ∫⁻ ω, (f + g) ω * r k ω ∂P = ∫⁻ ω, f ω * r k ω + g ω * r k ω ∂P := by
          congr 1; ext ω; rw [Pi.add_apply, add_mul]
      _ = ∫⁻ ω, f ω * r k ω ∂P + ∫⁻ ω, g ω * r k ω ∂P := lintegral_add_left (hf0.mul hrk) _
      _ ≤ ∫⁻ ω in s k, f ω ∂P + ∫⁻ ω in s k, g ω ∂P := add_le_add ihf ihg
      _ = ∫⁻ ω in s k, (f + g) ω ∂P := (lintegral_add_left hf0 _).symm
  · intro f hf hmon ih
    have hf0 : ∀ n, Measurable (f n) := fun n => (hf n).mono (hle k) le_rfl
    calc ∫⁻ ω, (⨆ n, f n ω) * r k ω ∂P = ∫⁻ ω, ⨆ n, f n ω * r k ω ∂P := by
          congr 1; ext ω; rw [ENNReal.iSup_mul]
      _ = ⨆ n, ∫⁻ ω, f n ω * r k ω ∂P := lintegral_iSup (fun n => (hf0 n).mul hrk)
          (fun n m h ω => mul_le_mul_left (hmon h ω) _)
      _ ≤ ⨆ n, ∫⁻ ω in s k, f n ω ∂P := iSup_mono ih
      _ = ∫⁻ ω in s k, ⨆ n, f n ω ∂P := (lintegral_iSup hf0 hmon).symm

noncomputable def bcPsi (n : ℕ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | j + 1 => fun ω => (s (j + n))ᶜ.indicator (fun ω => bcPsi n j ω * (1 + r (j + n) ω)) ω

include hmono hs hr in
lemma bcPsi_meas (n j : ℕ) : Measurable[ℱ (j + n)] (bcPsi s r n j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h1 : ℱ (j + n) ≤ ℱ (j + 1 + n) := hmono (by omega)
    have hsj : MeasurableSet[ℱ (j + 1 + n)] (s (j + n)) := by
      have := hs (j + n); rwa [show j + n + 1 = j + 1 + n by omega] at this
    exact Measurable.indicator ((ih.mono h1 le_rfl).mul
      (measurable_const.add ((hr (j + n)).mono h1 le_rfl))) hsj.compl

include hle hmono hs hr hcond in
lemma bcPsi_int (n j : ℕ) : ∫⁻ ω, bcPsi s r n j ω ∂P ≤ 1 := by
  induction j with
  | zero => simp [bcPsi]
  | succ j ih =>
    have hZ := bcPsi_meas ℱ hmono s hs r hr n j
    have hZ0 : Measurable (bcPsi s r n j) := hZ.mono (hle _) le_rfl
    have hrk : Measurable (r (j + n)) := (hr _).mono (hle _) le_rfl
    have hsm : MeasurableSet (s (j + n)) := hle _ _ (hs (j + n))
    calc ∫⁻ ω, bcPsi s r n (j + 1) ω ∂P
        = ∫⁻ ω in (s (j + n))ᶜ, bcPsi s r n j ω * (1 + r (j + n) ω) ∂P := by
          simp only [bcPsi]; rw [lintegral_indicator hsm.compl]
      _ = ∫⁻ ω in (s (j + n))ᶜ, bcPsi s r n j ω ∂P +
            ∫⁻ ω in (s (j + n))ᶜ, bcPsi s r n j ω * r (j + n) ω ∂P := by
          rw [← lintegral_add_left hZ0]; congr 1; ext ω; ring
      _ ≤ ∫⁻ ω in (s (j + n))ᶜ, bcPsi s r n j ω ∂P +
            ∫⁻ ω in s (j + n), bcPsi s r n j ω ∂P := by
          exact add_le_add le_rfl
            ((setLIntegral_le_lintegral _ _).trans (bc_fun P ℱ hle s r hr hcond _ hZ))
      _ = ∫⁻ ω, bcPsi s r n j ω ∂P := by rw [add_comm, lintegral_add_compl _ hsm]
      _ ≤ 1 := ih

lemma bcPsi_lower (n j : ℕ) (ω : Ω) (hω : ∀ i, i < j → ω ∉ s (i + n)) :
    1 + ∑ i ∈ Finset.range j, r (i + n) ω ≤ bcPsi s r n j ω := by
  induction j with
  | zero => simp [bcPsi]
  | succ j ih =>
    have ih' := ih fun i hi => hω i (by omega)
    simp only [bcPsi]
    rw [indicator_of_mem (show ω ∈ (s (j + n))ᶜ from hω j (by omega)), Finset.sum_range_succ]
    calc 1 + (∑ i ∈ Finset.range j, r (i + n) ω + r (j + n) ω)
        = (1 + ∑ i ∈ Finset.range j, r (i + n) ω) + r (j + n) ω := by ring
      _ ≤ (1 + ∑ i ∈ Finset.range j, r (i + n) ω) +
            (1 + ∑ i ∈ Finset.range j, r (i + n) ω) * r (j + n) ω := by
          gcongr; exact le_mul_of_one_le_left (by simp) le_self_add
      _ = (1 + ∑ i ∈ Finset.range j, r (i + n) ω) * (1 + r (j + n) ω) := by ring
      _ ≤ bcPsi s r n j ω * (1 + r (j + n) ω) := by gcongr

lemma bcPsi_mono (n j : ℕ) (ω : Ω) (hω : ∀ i, ω ∉ s (i + n)) :
    bcPsi s r n j ω ≤ bcPsi s r n (j + 1) ω := by
  simp only [bcPsi]
  rw [indicator_of_mem (show ω ∈ (s (j + n))ᶜ from hω j)]
  exact le_mul_of_one_le_right (by simp) le_self_add

include hle hmono hs hr hcond in

theorem cond_BC (hr1 : ∀ k ω, r k ω ≤ 1) :
    ∀ᵐ ω ∂P, ∑' k, r k ω = ⊤ → ∀ n, ∃ k, n ≤ k ∧ ω ∈ s k := by
  have key : ∀ n, P {ω | ∑' k, r k ω = ⊤ ∧ ∀ i, ω ∉ s (i + n)} = 0 := by
    intro n
    set Bad := {ω | ∑' k, r k ω = ⊤ ∧ ∀ i, ω ∉ s (i + n)}
    have hK : ∀ K : ℕ, ((K : ℝ≥0∞) + 1) * P Bad ≤ 1 := by
      intro K
      let E : ℕ → Set Ω := fun j => Bad ∩ {ω | (K : ℝ≥0∞) + 1 ≤ bcPsi s r n j ω}
      have hEm : Monotone E := by
        refine monotone_nat_of_le_succ fun j ω hω => ⟨hω.1, ?_⟩
        exact hω.2.trans (bcPsi_mono s r n j ω hω.1.2)
      have hsub : Bad ⊆ ⋃ j, E j := by
        intro ω hω
        have htail : ∑' i, r (i + n) ω = ⊤ := by
          have h := Summable.sum_add_tsum_nat_add' (f := fun i => r i ω) (k := n)
            ENNReal.summable
          rw [hω.1] at h
          by_contra hne
          have hfin : ∑ i ∈ Finset.range n, r i ω < ⊤ :=
            ENNReal.sum_lt_top.2 fun i _ => (hr1 i ω).trans_lt ENNReal.one_lt_top
          exact ENNReal.add_ne_top.2 ⟨hfin.ne, hne⟩ h
        rw [ENNReal.tsum_eq_iSup_nat] at htail
        have : (K : ℝ≥0∞) < ⨆ j, ∑ i ∈ Finset.range j, r (i + n) ω := by
          rw [htail]; exact ENNReal.natCast_lt_top K
        obtain ⟨j, hj⟩ := lt_iSup_iff.1 this
        refine mem_iUnion.2 ⟨j, hω, ?_⟩
        refine le_trans ?_ (bcPsi_lower s r n j ω fun i _ => hω.2 i)
        rw [add_comm]; gcongr
      calc ((K : ℝ≥0∞) + 1) * P Bad ≤ ((K : ℝ≥0∞) + 1) * P (⋃ j, E j) := by
            gcongr
        _ = ⨆ j, ((K : ℝ≥0∞) + 1) * P (E j) := by
            rw [hEm.measure_iUnion, ENNReal.mul_iSup]
        _ ≤ 1 := by
            refine iSup_le fun j => ?_
            have hm : Measurable (bcPsi s r n j) :=
              (bcPsi_meas ℱ hmono s hs r hr n j).mono (hle _) le_rfl
            calc ((K : ℝ≥0∞) + 1) * P (E j)
                ≤ ((K : ℝ≥0∞) + 1) * P {ω | (K : ℝ≥0∞) + 1 ≤ bcPsi s r n j ω} := by
                  gcongr; exact inter_subset_right
              _ ≤ ∫⁻ ω, bcPsi s r n j ω ∂P := mul_meas_ge_le_lintegral₀ hm.aemeasurable _
              _ ≤ 1 := bcPsi_int P ℱ hle hmono s hs r hr hcond n j
    by_contra hne
    obtain ⟨K, hK'⟩ := ENNReal.exists_nat_mul_gt hne ENNReal.one_ne_top
    have := hK K
    have h2 : (K : ℝ≥0∞) * P Bad ≤ ((K : ℝ≥0∞) + 1) * P Bad := by gcongr; exact le_self_add
    exact absurd (hK'.trans_le (h2.trans this)) (lt_irrefl _)
  have hall : ∀ᵐ ω ∂P, ∀ n, ω ∉ {ω | ∑' k, r k ω = ⊤ ∧ ∀ i, ω ∉ s (i + n)} := by
    rw [ae_all_iff]; intro n
    exact measure_eq_zero_iff_ae_notMem.1 (key n)
  filter_upwards [hall] with ω hω htop n
  have := hω n
  simp only [mem_setOf_eq, not_and, not_forall, not_not] at this
  obtain ⟨i, hi⟩ := this htop
  exact ⟨i + n, by omega, hi⟩

end BC

end BQ4_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

lemma tsum_top_of_infinite (f : ℕ → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ 0)
    (hinf : {k | a ≤ f k}.Infinite) : ∑' k, f k = ⊤ := by
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = a * Measure.count {k | a ≤ f k} := by
        rw [Measure.count_apply_infinite hinf, ENNReal.mul_top ha]
    _ = ∑' k, {k | a ≤ f k}.indicator (fun _ => a) k := by
        rw [← lintegral_count, lintegral_indicator_const (MeasurableSet.of_discrete) a]
    _ ≤ ∑' k, f k := ENNReal.tsum_le_tsum fun k => by
        by_cases hk : a ≤ f k
        · rw [indicator_of_mem (show k ∈ {k | a ≤ f k} from hk)]; exact hk
        · rw [indicator_of_notMem (show k ∉ {k | a ≤ f k} from hk)]; exact bot_le

lemma infinite_of_unbounded {p : ℕ → Prop} (h : ∀ n, ∃ k, n ≤ k ∧ p k) : {k | p k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨k, hk, hp⟩ := h (n + 1)
  exact ⟨k, hp, by omega⟩

lemma sum_Ico_lint (g : ℝ → ℝ≥0∞) {h : ℝ} (hh : 0 ≤ h) (M : ℕ) :
    ∑ j ∈ Finset.range M, ∫⁻ t in Ico ((j : ℝ) * h) ((j : ℝ) * h + h), g t =
      ∫⁻ t in Ico (0 : ℝ) ((M : ℝ) * h), g t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ico
      (Ico_disjoint_Ico_same), Ico_union_Ico_eq_Ico (by positivity) (le_add_of_nonneg_right hh)]
    push_cast; ring_nf

lemma lint_grid_split (g : ℝ → ℝ≥0∞) (hg : Measurable g) {h : ℝ} (hh : 0 ≤ h) (M : ℕ) :
    ∫⁻ u in Ico (0 : ℝ) h, ∑ j ∈ Finset.range M, g (u + (j : ℝ) * h) =
      ∫⁻ t in Ico (0 : ℝ) ((M : ℝ) * h), g t := by
  rw [lintegral_finsetSum (f := fun (j : ℕ) (u : ℝ) => g (u + (j : ℝ) * h)) _
    fun j _ => hg.comp (measurable_add_const _)]
  rw [← sum_Ico_lint g hh M]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_Ico g 0 h ((j : ℝ) * h), zero_add, add_comm h]

lemma Ico_grid_disjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Ico ((n : ℝ) * h) ((n : ℝ) * h + h)) := by
  intro n m hnm
  refine Set.disjoint_left.2 fun t h1 h2 => hnm ?_
  have a1 : (n : ℝ) < m + 1 := by
    by_contra hc; push Not at hc
    have : ((m : ℝ) + 1) * h ≤ n * h := mul_le_mul_of_nonneg_right hc hh.le
    linarith [h1.1, h2.2]
  have a2 : (m : ℝ) < n + 1 := by
    by_contra hc; push Not at hc
    have : ((n : ℝ) + 1) * h ≤ m * h := mul_le_mul_of_nonneg_right hc hh.le
    linarith [h2.1, h1.2]
  have b1 : n < m + 1 := by exact_mod_cast a1
  have b2 : m < n + 1 := by exact_mod_cast a2
  omega

lemma occupation_ge (f : ℝ → ℝ≥0∞) (hf : Measurable f) {h : ℝ} (hh : 0 < h) :
    ∫⁻ u in Ico (0 : ℝ) h, ∑' n : ℕ, f (u + (n : ℝ) * h) ≤ ∫⁻ t in Ici (0 : ℝ), f t := by
  rw [lintegral_tsum (f := fun (n : ℕ) (u : ℝ) => f (u + (n : ℝ) * h))
    fun n => (hf.comp (measurable_add_const _)).aemeasurable]
  have e : ∀ n : ℕ, ∫⁻ u in Ico (0 : ℝ) h, f (u + (n : ℝ) * h) =
      ∫⁻ t in Ico ((n : ℝ) * h) ((n : ℝ) * h + h), f t := fun n => by
    rw [shift_Ico f 0 h ((n : ℝ) * h), zero_add, add_comm h]
  simp_rw [e]
  rw [← lintegral_iUnion (fun n => measurableSet_Ico) (Ico_grid_disjoint hh)]
  refine lintegral_mono_set ?_
  intro t ht
  obtain ⟨n, hn⟩ := mem_iUnion.1 ht
  exact le_trans (by positivity) hn.1

end BQ4_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

noncomputable def Gf (F : MarkovFamily S Ω) (B : Set S) (M : ℕ) (h : ℝ) (u : ℝ) (y : S) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range M, F.transition (Real.toNNReal (u + (j : ℝ) * h)) y B

noncomputable def Nf (F : MarkovFamily S Ω) (x : S) (B : Set S) (h : ℝ) (u : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, B.indicator (fun _ => (1 : ℝ≥0∞)) (F.path x (Real.toNNReal (u + (n : ℝ) * h)) ω)

lemma Gf_le (F : MarkovFamily S Ω) (B : Set S) (M : ℕ) (h u : ℝ) (y : S) :
    Gf F B M h u y ≤ M := by
  unfold Gf
  calc ∑ j ∈ Finset.range M, F.transition (Real.toNNReal (u + (j : ℝ) * h)) y B
      ≤ ∑ j ∈ Finset.range M, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
        have := F.kernel_probability (Real.toNNReal (u + (j : ℝ) * h)) y; exact prob_le_one
    _ = M := by simp

lemma Gf_meas2 (F : MarkovFamily S Ω) {B : Set S} (hB : MeasurableSet B) (M : ℕ) (h : ℝ)
    {α : Type*} [MeasurableSpace α] {U : α → ℝ} {Y : α → S} (hU : Measurable U)
    (hY : Measurable Y) : Measurable (fun a => Gf F B M h (U a) (Y a)) := by
  unfold Gf
  exact Finset.measurable_sum _ fun j _ => measurable_transition_apply F
    (measurable_real_toNNReal.comp (hU.add_const _)) hY hB

lemma Nf_meas2 (F : MarkovFamily S Ω) (x : S) {B : Set S} (hB : MeasurableSet B) (h : ℝ) :
    Measurable (fun p : ℝ × Ω => Nf F x B h p.1 p.2) := by
  unfold Nf
  refine Measurable.ennreal_tsum fun n => ?_
  exact (measurable_const.indicator hB).comp (measurable_path_comp F x
    (measurable_real_toNNReal.comp (measurable_fst.add_const _)) measurable_snd)

def succSet (F : MarkovFamily S Ω) (x : S) (V : S → ℝ) (hV : Measurable V) (c κ₀ : ℝ)
    (B : Set S) (M : ℕ) (r : ℕ) (u : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ j, j < M ∧ F.path x ((sig F x V hV c κ₀ (r + k * M)).τ ω +
    Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ))) ω ∈ B}

section perU
variable (F : MarkovFamily S Ω) (x : S) {V : S → ℝ} (hV : Measurable V) {c κ₀ : ℝ}
  (hc : 0 < c) (hκ : 0 < κ₀) {B : Set S} (hB : MeasurableSet B) {M : ℕ} (hM : 0 < M)

include hc hκ hM in
lemma trial_spacing (r k : ℕ) {u : ℝ} (hu : u ∈ Ico 0 ((hstep c κ₀ : ℝ≥0) : ℝ)) (j : ℕ)
    (hj : j < M) (ω : Ω) :
    (sig F x V hV c κ₀ (r + k * M)).τ ω + Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ)) ≤
      (sig F x V hV c κ₀ (r + (k + 1) * M)).τ ω := by
  have h1 := sig_spacing F x hV hc hκ (r + k * M) M ω
  have e : r + k * M + M = r + (k + 1) * M := by ring
  rw [e] at h1
  refine le_trans ?_ h1
  gcongr
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have hh : (0 : ℝ) ≤ (hstep c κ₀ : ℝ) := NNReal.coe_nonneg _
  nlinarith [hu.2]

include hc hκ hM hB in
lemma succSet_meas (r : ℕ) {u : ℝ} (hu : u ∈ Ico 0 ((hstep c κ₀ : ℝ≥0) : ℝ)) (k : ℕ) :
    MeasurableSet[(sig F x V hV c κ₀ (r + (k + 1) * M)).sigma]
      (succSet F x V hV c κ₀ B M r u k) := by
  have : succSet F x V hV c κ₀ B M r u k = ⋃ j ∈ Finset.range M,
      (fun ω => F.path x (((sig F x V hV c κ₀ (r + k * M)).addConst
        (Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ)))).τ ω) ω) ⁻¹' B := by
    ext ω; simp [succSet, CST.addConst_τ]
  rw [this]
  refine MeasurableSet.biUnion (Finset.range M).countable_toSet fun j hj => ?_
  have hj' : j < M := Finset.mem_range.1 hj
  refine CST.sigma_mono _ _ (fun ω => ?_) _
    (((sig F x V hV c κ₀ (r + k * M)).addConst _).measurable_path_sigma hB)
  rw [CST.addConst_τ]
  exact trial_spacing F x hV hc hκ hM r k hu j hj' ω

include hc hκ hM hB in
lemma succ_cond (r : ℕ) {u : ℝ} (k : ℕ) {E : Set Ω}
    (hE : MeasurableSet[(sig F x V hV c κ₀ (r + k * M)).sigma] E) :
    ∫⁻ ω in E, Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω) / M ∂F.probability ≤
      F.probability (E ∩ succSet F x V hV c κ₀ B M r u k) := by
  set T := sig F x V hV c κ₀ (r + k * M)
  have hY : Measurable (Y F x hV c κ₀ (r + k * M)) := Y_measurable F x hV c κ₀ _
  have hE0 : MeasurableSet E := T.sigma_le _ hE
  have hterm : ∀ j : ℕ, j < M →
      ∫⁻ ω in E, F.transition (Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ)))
        (Y F x hV c κ₀ (r + k * M) ω) B ∂F.probability ≤
        F.probability (E ∩ succSet F x V hV c κ₀ B M r u k) := by
    intro j hj
    set t := Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ))
    have hX : Measurable (fun ω => F.path x (T.τ ω + t) ω) :=
      measurable_path_comp F x (T.measurable_τ.add_const t) measurable_id
    have hsm := T.sm_lintegral hE t (f := B.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hB)
    have e1 : ∀ ω, ∫⁻ y, B.indicator (fun _ => (1 : ℝ≥0∞)) y ∂(F.transition t (F.path x (T.τ ω) ω))
        = F.transition t (F.path x (T.τ ω) ω) B := fun ω => lintegral_indicator_one hB
    simp_rw [e1] at hsm
    have e2 : ∫⁻ ω in E, B.indicator (fun _ => (1 : ℝ≥0∞)) (F.path x (T.τ ω + t) ω) ∂F.probability
        = F.probability ((fun ω => F.path x (T.τ ω + t) ω) ⁻¹' B ∩ E) := by
      rw [← Measure.restrict_apply (hX hB), ← lintegral_indicator_one (hX hB)]
      rfl
    calc ∫⁻ ω in E, F.transition t (Y F x hV c κ₀ (r + k * M) ω) B ∂F.probability
        = F.probability ((fun ω => F.path x (T.τ ω + t) ω) ⁻¹' B ∩ E) := by
          rw [← e2, hsm]; rfl
      _ ≤ _ := by
          refine measure_mono fun ω hω => ⟨hω.2, j, hj, hω.1⟩
  have hGm : Measurable (fun ω => Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω)) :=
    Gf_meas2 F hB M _ measurable_const hY
  calc ∫⁻ ω in E, Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω) / M ∂F.probability
      = (∫⁻ ω in E, Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω) ∂F.probability)
          * (M : ℝ≥0∞)⁻¹ := by
        simp_rw [div_eq_mul_inv]; exact lintegral_mul_const _ hGm
    _ ≤ (M * F.probability (E ∩ succSet F x V hV c κ₀ B M r u k)) * (M : ℝ≥0∞)⁻¹ := by
        gcongr
        unfold Gf
        rw [lintegral_finsetSum _ fun j _ => measurable_transition_apply F measurable_const hY hB]
        calc ∑ j ∈ Finset.range M, ∫⁻ ω in E, F.transition
              (Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ))) (Y F x hV c κ₀ (r + k * M) ω) B
              ∂F.probability
            ≤ ∑ j ∈ Finset.range M, F.probability (E ∩ succSet F x V hV c κ₀ B M r u k) :=
              Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.1 hj)
          _ = _ := by simp
    _ = F.probability (E ∩ succSet F x V hV c κ₀ B M r u k) := by
        rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne')
          (ENNReal.natCast_ne_top M), one_mul]

lemma hstep_pos (hc : 0 < c) (hκ : 0 < κ₀) : 0 < hstep c κ₀ :=
  Real.toNNReal_pos.2 (mul_pos hc hκ)

include hc hκ hM hB in
lemma per_u (r : ℕ) {u : ℝ} (hu : u ∈ Ico 0 ((hstep c κ₀ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂F.probability, ∑' k, Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω) / M = ⊤ →
      Nf F x B (hstep c κ₀ : ℝ) u ω = ⊤ := by
  have := F.probability_one
  have hmono : Monotone (fun k => (sig F x V hV c κ₀ (r + k * M)).sigma) := fun k k' hkk' =>
    sigma_sig_mono F x hV c κ₀ (Nat.add_le_add_left (Nat.mul_le_mul_right M hkk') r)
  have hGy : Measurable (fun y => Gf F B M (hstep c κ₀ : ℝ) u y) :=
    Gf_meas2 F hB M _ measurable_const measurable_id
  have hbc := cond_BC F.probability (fun k => (sig F x V hV c κ₀ (r + k * M)).sigma)
    (fun k => CST.sigma_le _) hmono (fun k => succSet F x V hV c κ₀ B M r u k)
    (fun k => succSet_meas F x hV hc hκ hB hM r hu k)
    (fun k ω => Gf F B M (hstep c κ₀ : ℝ) u (Y F x hV c κ₀ (r + k * M) ω) / M)
    (fun k => (hGy.comp (Y_measurable_sigma F x hV c κ₀ _)).div_const _)
    (fun k E hE => succ_cond F x hV hc hκ hB hM r k hE)
    (fun k ω => ENNReal.div_le_of_le_mul (by rw [one_mul]; exact Gf_le F B M _ u _))
  filter_upwards [hbc] with ω hω htop
  have hinf := hω htop
  unfold Nf
  refine tsum_top_of_infinite _ one_ne_zero (infinite_of_unbounded fun n => ?_)
  obtain ⟨k, hk, j, hj, hmem⟩ := hinf n
  obtain ⟨i, hi⟩ := sig_grid F x hV c κ₀ (r + k * M) ω
  have hik : k ≤ i := by
    have h1 := sig_spacing F x hV hc hκ 0 (r + k * M) ω
    rw [sig_zero, zero_add, zero_add, hi] at h1
    have h2 : ((r + k * M : ℕ) : ℝ≥0) ≤ (i : ℝ≥0) :=
      le_of_mul_le_mul_right h1 (hstep_pos hc hκ)
    have h3 : r + k * M ≤ i := by exact_mod_cast h2
    have h4 : k ≤ k * M := Nat.le_mul_of_pos_right k hM
    omega
  refine ⟨i + j, by omega, ?_⟩
  have htime : (sig F x V hV c κ₀ (r + k * M)).τ ω +
      Real.toNNReal (u + (j : ℝ) * (hstep c κ₀ : ℝ)) =
      Real.toNNReal (u + ((i + j : ℕ) : ℝ) * (hstep c κ₀ : ℝ)) := by
    have hh : (0 : ℝ) ≤ (hstep c κ₀ : ℝ) := NNReal.coe_nonneg _
    have hu0 : 0 ≤ u := hu.1
    rw [hi]
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  rw [htime] at hmem
  rw [indicator_of_mem hmem]

end perU

end BQ4_HR

open BQ3_HR MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace BQ4_HR

lemma pigeonhole_res {P : ℕ → Prop} {M : ℕ} (hM : 0 < M) (h : ∀ m, ∃ j, m ≤ j ∧ P j) :
    ∃ r, ∀ n, ∃ k, n ≤ k ∧ P (r + k * M) := by
  by_contra hc
  push Not at hc
  choose N hN using hc
  set n0 := ∑ r ∈ Finset.range M, N r
  obtain ⟨j, hj, hPj⟩ := h (M * n0)
  have hk : n0 ≤ j / M := (Nat.le_div_iff_mul_le hM).2 (by rw [mul_comm]; exact hj)
  have hr : j % M < M := Nat.mod_lt _ hM
  have hNr : N (j % M) ≤ n0 :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
  have := hN (j % M) (j / M) (hNr.trans hk)
  rw [Nat.mod_add_div' j M] at this
  exact this hPj

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

lemma superlevel_measure {g : ℝ → ℝ≥0∞} (hg : Measurable g) {h : ℝ} (hh : 0 < h) {M : ℕ}
    (hgM : ∀ u, g u ≤ M) {p : ℝ≥0∞} (hpfin : p ≠ ⊤)
    (hint : p ≤ ∫⁻ u in Ico (0 : ℝ) h, g u) :
    p / 2 ≤ M * volume {u | u ∈ Ico (0 : ℝ) h ∧ p / 2 / ENNReal.ofReal h ≤ g u} := by
  set c0 := p / 2 / ENNReal.ofReal h
  set U := {u | u ∈ Ico (0 : ℝ) h ∧ c0 ≤ g u}
  have hUm : MeasurableSet U := measurableSet_Ico.inter (measurableSet_le measurable_const hg)
  have hc0 : c0 * ENNReal.ofReal h = p / 2 :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top
  have h1 : ∫⁻ u in Ico (0 : ℝ) h, g u ≤
      ∫⁻ u in Ico (0 : ℝ) h, (U.indicator (fun _ => (M : ℝ≥0∞)) u + c0) := by
    refine setLIntegral_mono' measurableSet_Ico fun u hu => ?_
    by_cases hU : u ∈ U
    · rw [indicator_of_mem hU]; exact (hgM u).trans le_self_add
    · rw [indicator_of_notMem hU, zero_add]
      exact (not_le.1 fun h' => hU ⟨hu, h'⟩).le
  have h2 : ∫⁻ u in Ico (0 : ℝ) h, (U.indicator (fun _ => (M : ℝ≥0∞)) u + c0) =
      M * volume U + p / 2 := by
    rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hUm, setLIntegral_const,
      Measure.restrict_apply hUm, inter_eq_left.2 (fun u hu => hu.1), Real.volume_Ico, sub_zero,
      hc0]
  have h3 : p / 2 + p / 2 ≤ M * volume U + p / 2 := by
    rw [ENNReal.add_halves]; exact hint.trans (h1.trans h2.le)
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hpfin two_ne_zero)).1 h3

lemma occ_top (F : MarkovFamily S Ω) {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {c ε κ₀ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ₀)
    (hdrift : ∀ x (t : ℝ≥0),
           c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
           ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))
    {B : Set S} (hB : MeasurableSet B) {M : ℕ} (hM : 0 < M) {p : ℝ≥0∞} (hp0 : 0 < p)
    (hpfin : p ≠ ⊤)
    (hGint : ∀ y, V y ≤ κ₀ → p ≤ ∫⁻ u in Ico (0 : ℝ) (hstep c κ₀ : ℝ),
      Gf F B M (hstep c κ₀ : ℝ) u y) (x : S) :
    ∀ᵐ ω ∂F.probability,
      (∫⁻ t : ℝ in Ici 0, B.indicator (fun _ => (1 : ℝ≥0∞)) (F.path x (Real.toNNReal t) ω)) = ⊤ := by
  have := F.probability_one
  set h : ℝ := (hstep c κ₀ : ℝ)
  have hh : 0 < h := by simp only [h]; exact_mod_cast hstep_pos hc hκ
  set c0 := p / 2 / ENNReal.ofReal h
  let U : S → Set ℝ := fun y => {u | u ∈ Ico (0 : ℝ) h ∧ c0 ≤ Gf F B M h u y}
  have hUm : ∀ y, MeasurableSet (U y) := fun y => measurableSet_Ico.inter
    (measurableSet_le measurable_const (Gf_meas2 F hB M h measurable_id measurable_const))
  set δ := p / 2 / M
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.div_pos hp0.ne' ENNReal.ofNat_ne_top).ne'
    (ENNReal.natCast_ne_top M)
  have hUδ : ∀ y, V y ≤ κ₀ → δ ≤ volume (U y) := fun y hy =>
    ENNReal.div_le_of_le_mul' (superlevel_measure (Gf_meas2 F hB M h measurable_id
      measurable_const) hh (fun u => Gf_le F B M h u y) hpfin (hGint y hy))
  have hc0 : c0 / M ≠ 0 := (ENNReal.div_pos (ENNReal.div_pos (ENNReal.div_pos hp0.ne'
    ENNReal.ofNat_ne_top).ne' ENNReal.ofReal_ne_top).ne' (ENNReal.natCast_ne_top M)).ne'

  let Gs : ℕ → ℝ × Ω → ℝ≥0∞ := fun r q =>
    ∑' k, Gf F B M h q.1 (Y F x hV c κ₀ (r + k * M) q.2) / M
  have hGs : ∀ r, Measurable (Gs r) := fun r => Measurable.ennreal_tsum fun k =>
    (Gf_meas2 F hB M h measurable_fst ((Y_measurable F x hV c κ₀ _).comp measurable_snd)).div_const _
  let Bad : ℕ → Set (ℝ × Ω) := fun r =>
    {q | q.1 ∈ Ico (0 : ℝ) h ∧ Gs r q = ⊤ ∧ Nf F x B h q.1 q.2 ≠ ⊤}
  have hBadm : ∀ r, MeasurableSet (Bad r) := fun r =>
    (measurable_fst measurableSet_Ico).inter (((hGs r) (measurableSet_singleton ⊤)).inter
      ((Nf_meas2 F x hB h) (measurableSet_singleton ⊤)).compl)
  have hBad0 : ∀ r, ∀ᵐ ω ∂F.probability, volume ((fun u => (u, ω)) ⁻¹' Bad r) = 0 := by
    intro r
    have h0 : (volume.prod F.probability) (Bad r) = 0 := by
      rw [Measure.prod_apply (hBadm r)]
      have : ∀ u : ℝ, F.probability (Prod.mk u ⁻¹' Bad r) = 0 := by
        intro u
        by_cases hu : u ∈ Ico (0 : ℝ) h
        · have hpu := per_u F x hV hc hκ hB hM r hu
          rw [ae_iff] at hpu
          refine measure_mono_null ?_ hpu
          intro ω hω
          simp only [mem_preimage, Bad, mem_setOf_eq, Gs] at hω
          simp only [mem_setOf_eq]
          exact fun himp => hω.2.2 (himp hω.2.1)
        · have : Prod.mk u ⁻¹' Bad r = ∅ := by
            ext ω; simp only [mem_preimage, Bad, mem_setOf_eq, mem_empty_iff_false, iff_false]
            exact fun hω => hu hω.1
          rw [this, measure_empty]
      simp [this]
    rw [Measure.prod_apply_symm (hBadm r)] at h0
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hBadm r))).1 h0
  filter_upwards [recurrent_visits hV hV0 hc hε hε1 hκ hdrift (x := x),
    ae_all_iff.2 hBad0] with ω hrec hbad
  obtain ⟨r, hr⟩ := pigeonhole_res hM hrec

  let A : ℕ → Set ℝ := fun n => ⋃ k, ⋃ (_ : n ≤ k), U (Y F x hV c κ₀ (r + k * M) ω)
  have hAanti : Antitone A := fun n n' hnn' u hu => by
    simp only [A, mem_iUnion] at hu ⊢
    obtain ⟨k, hk, hu⟩ := hu; exact ⟨k, hnn'.trans hk, hu⟩
  have hAsub : ∀ n, A n ⊆ Ico (0 : ℝ) h := fun n u hu => by
    simp only [A, mem_iUnion] at hu
    obtain ⟨k, _, hu⟩ := hu; exact hu.1
  have hL : δ ≤ volume (⋂ n, A n) := by
    rw [hAanti.measure_iInter (fun n => (MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hUm _).nullMeasurableSet)
      ⟨0, ((measure_mono (hAsub 0)).trans_lt (by simp)).ne⟩]
    refine le_iInf fun n => ?_
    obtain ⟨k, hk, hVk⟩ := hr n
    exact (hUδ _ hVk).trans (measure_mono (subset_iUnion₂_of_subset k hk subset_rfl))
  have hLsub : (⋂ n, A n) \ ((fun u => (u, ω)) ⁻¹' Bad r) ⊆
      {u | Nf F x B h u ω = ⊤} ∩ Ico (0 : ℝ) h := by
    intro u ⟨hu, hub⟩
    have hu' : ∀ n, ∃ k, n ≤ k ∧ u ∈ U (Y F x hV c κ₀ (r + k * M) ω) := fun n => by
      have := mem_iInter.1 hu n
      simp only [A, mem_iUnion] at this
      obtain ⟨k, hk, h'⟩ := this; exact ⟨k, hk, h'⟩
    have hIco : u ∈ Ico (0 : ℝ) h := hAsub 0 (mem_iInter.1 hu 0)
    have hGtop : Gs r (u, ω) = ⊤ := by
      refine tsum_top_of_infinite _ hc0 (infinite_of_unbounded fun n => ?_)
      obtain ⟨k, hk, hUk⟩ := hu' n
      exact ⟨k, hk, ENNReal.div_le_div_right hUk.2 _⟩
    refine ⟨?_, hIco⟩
    by_contra hN
    exact hub ⟨hIco, hGtop, hN⟩
  have hNm : Measurable (fun u => Nf F x B h u ω) :=
    (Nf_meas2 F x hB h).comp (measurable_id.prodMk measurable_const)
  have hpos : (volume.restrict (Ico (0 : ℝ) h)) {u | Nf F x B h u ω = ⊤} ≠ 0 := by
    rw [Measure.restrict_apply' measurableSet_Ico]
    refine (lt_of_lt_of_le hδ (hL.trans ?_)).ne'
    rw [← measure_sdiff_null (hbad r)]
    exact measure_mono hLsub
  have htop := lintegral_eq_top_of_measure_eq_top_ne_zero hNm.aemeasurable hpos
  have hf : Measurable (fun t : ℝ => B.indicator (fun _ => (1 : ℝ≥0∞))
      (F.path x (Real.toNNReal t) ω)) :=
    (measurable_const.indicator hB).comp
      (measurable_path_comp F x measurable_real_toNNReal measurable_const)
  have := occupation_ge _ hf hh
  exact top_le_iff.1 (htop ▸ this)

end BQ4_HR

open BQ3_HR MeasureTheory Set
open scoped ENNReal NNReal

theorem BQ3_HR.recur_main {S Ω : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) (V : S → ℝ)
    (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite F {x | V x ≤ κ})
    (hdrift : ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀)) :
    ∃ φ : Measure S, φ ≠ 0 ∧ SigmaFinite φ ∧
      ∀ B, MeasurableSet B → 0 < φ B → ∀ x,
        ∀ᵐ ω ∂F.probability,
          (∫⁻ t : ℝ in Ici 0, B.indicator (fun _ => (1 : ℝ≥0∞))
            (F.path x (Real.toNNReal t) ω)) = ⊤ := by
  obtain ⟨c, ε, κ₀, hc, hε, hε1, hκ, hdr⟩ := hdrift
  have hV := BQ4_HR.measurable_V F V hV0 hp
  obtain ⟨⟨y0, hy0⟩, -, a, ha, -, ν, hν0, hν⟩ := hp κ₀ hκ
  have hνle : ν univ ≤ 1 := BQ4_HR.nu_univ_le F ν a y0 (hν y0 hy0)
  have : IsFiniteMeasure ν := ⟨hνle.trans_lt ENNReal.one_lt_top⟩
  have hφu := BQ4_HR.phi_univ F ν
  have hφfin : IsFiniteMeasure (BQ4_HR.phi F ν) :=
    ⟨by rw [hφu]; exact hνle.trans_lt ENNReal.one_lt_top⟩
  refine ⟨BQ4_HR.phi F ν, ?_, inferInstance, ?_⟩
  · intro h0
    have : ν univ = 0 := by rw [← hφu, h0]; rfl
    exact hν0 (Measure.measure_univ_eq_zero.1 this)
  · intro B hB hφB x
    set h := ((BQ4_HR.hstep c κ₀ : ℝ≥0) : ℝ)
    have hh : 0 < h := by exact_mod_cast BQ4_HR.hstep_pos hc hκ
    set p := BQ4_HR.phi F ν B / 2
    have hp0 : 0 < p := ENNReal.div_pos hφB.ne' ENNReal.ofNat_ne_top
    have hpfin : p ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
    obtain ⟨T, hT⟩ := BQ4_HR.exists_T a hp0
    have hq : ∀ y, V y ≤ κ₀ →
        p ≤ ∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y B := by
      intro y hy
      have h1 := BQ4_HR.phi_bound F ν a y (hν y hy) hB T
      have h2 : p + p ≤ (∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y B) + p := by
        rw [ENNReal.add_halves]; exact h1.trans (add_le_add le_rfl hT.le)
      exact (ENNReal.add_le_add_iff_right hpfin).1 h2
    set M := ⌈((T : ℝ) + 1) / h⌉₊ + 1
    have hM : 0 < M := Nat.succ_pos _
    have hTM : (T : ℝ) + 1 < M * h := by
      have := Nat.le_ceil (((T : ℝ) + 1) / h)
      rw [div_le_iff₀ hh] at this
      simp only [M]; push_cast; nlinarith
    have hGint : ∀ y, V y ≤ κ₀ → p ≤ ∫⁻ u in Ico (0 : ℝ) h, BQ4_HR.Gf F B M h u y := by
      intro y hy
      have hg : Measurable (fun t : ℝ => F.transition (Real.toNNReal t) y B) :=
        BQ4_HR.measurable_transition_apply F measurable_real_toNNReal measurable_const hB
      calc p ≤ ∫⁻ r in Icc (0 : ℝ) (T + 1), F.transition (Real.toNNReal r) y B := hq y hy
        _ ≤ ∫⁻ t in Ico (0 : ℝ) (M * h), F.transition (Real.toNNReal t) y B := by
            refine lintegral_mono_set fun t ht => ⟨ht.1, ?_⟩
            linarith [ht.2]
        _ = ∫⁻ u in Ico (0 : ℝ) h, ∑ j ∈ Finset.range M,
              F.transition (Real.toNNReal (u + (j : ℝ) * h)) y B :=
            (BQ4_HR.lint_grid_split _ hg hh.le M).symm
        _ = ∫⁻ u in Ico (0 : ℝ) h, BQ4_HR.Gf F B M h u y := rfl
    exact BQ4_HR.occ_top F hV hV0 hc hε hε1 hκ hdr hB hM hp0 hpfin hGint x

namespace BQ3_HR
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma X_meas (p : BramsonQueueing.Fluid.MarkovProcess S Ω) (x : S) (t : ℝ≥0) :
    Measurable (p.X x t) :=
  (p.adapted x t).mono ((p.filtration x).le t) le_rfl

noncomputable def toFamily (p : BramsonQueueing.Fluid.MarkovProcess S Ω) (μ : Measure Ω)
    (hμ : ∀ x, p.law x = μ) (x0 : S) : MarkovFamily S Ω where
  probability := μ
  probability_one := by rw [← hμ x0]; exact p.probability x0
  path := p.X
  transition := p.transition
  filtration x t := p.filtration x t
  filtration_le x t := (p.filtration x).le t
  filtration_mono x := fun _ _ h => (p.filtration x).mono h
  filtration_right x t := p.filtration_right_continuous x t
  filtration_complete x t N B hN hN0 hBN := p.complete x t B N hN (by rw [hμ]; exact hN0) hBN
  adapted := p.adapted
  joint_path := p.jointly_measurable
  starts x := by rw [← hμ x]; exact p.initial x
  right_paths x := by rw [← hμ x]; exact p.right_continuous x
  kernel_probability := p.transition_probability
  kernel_measurable := p.transition_measurable
  transition_law t x := by
    ext B hB
    rw [Measure.map_apply (X_meas p x t) hB, p.transition_law x t B hB, hμ]; rfl
  semigroup := p.semigroup
  strong_markov x τ hτ E hE t B hB := by
    set τ' : Ω → WithTop ℝ≥0 := fun ω => (τ ω : WithTop ℝ≥0) with hτ'
    have hst : MeasureTheory.IsStoppingTime (p.filtration x) τ' := by
      intro i
      have : {ω | τ' ω ≤ (i : WithTop ℝ≥0)} = {ω | τ ω ≤ i} := by
        ext ω; exact WithTop.coe_le_coe
      rw [this]; exact hτ i
    have hEm : MeasurableSet[hst.measurableSpace] E := by
      refine ⟨?_, fun i => ?_⟩
      · have hU : E = ⋃ n : ℕ, E ∩ {ω | τ ω ≤ (n : ℝ≥0)} := by
          ext ω; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
          constructor
          · intro h; obtain ⟨n, hn⟩ := exists_nat_ge (τ ω); exact ⟨n, h, hn⟩
          · rintro ⟨n, h, -⟩; exact h
        rw [hU]
        refine MeasurableSet.iUnion fun n => ?_
        exact (le_iSup (fun t => (p.filtration x t : MeasurableSpace Ω)) (n : ℝ≥0)) _ (hE n)
      · have : E ∩ {ω | τ' ω ≤ (i : WithTop ℝ≥0)} = E ∩ {ω | τ ω ≤ i} := by
          ext ω; simp only [mem_inter_iff, mem_setOf_eq]; exact and_congr_right fun _ => WithTop.coe_le_coe
        rw [this]; exact hE i
    have h := p.strong_markov x τ' hst t E B hEm hB
    have hset : E ∩ {ω | τ' ω ≠ ⊤} = E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hτ']; exact and_iff_left WithTop.coe_ne_top
    rw [hset] at h
    simp only [hτ', WithTop.untopD_coe, hμ] at h
    exact h

end BQ3_HR

open MeasureTheory Set Filter
open scoped ENNReal NNReal

theorem solution {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (p : BramsonQueueing.Fluid.MarkovProcess S Ω) (μ : Measure Ω) (hμ : ∀ x, p.law x = μ)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → BramsonQueueing.Fluid.Petite p {x | V x ≤ κ})
    (hdrift : (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))) :
    BramsonQueueing.Fluid.Harris p := by
  obtain ⟨⟨x0, -⟩, -⟩ := hp 1 one_pos
  set F := BQ3_HR.toFamily p μ hμ x0
  have hpF : ∀ κ : ℝ, 0 < κ → BQ3_HR.Petite F {x | V x ≤ κ} := fun κ hκ => hp κ hκ
  obtain ⟨φ, hφ0, hφs, hφ⟩ := BQ3_HR.recur_main F V hV0 hpF hdrift
  refine ⟨φ, hφ0, hφs, fun A hA hφA x => ?_⟩
  have hae := hφ A hA hφA x
  have hae' : ∀ᵐ ω ∂μ, BramsonQueueing.Fluid.occupation p A x ω = ⊤ := hae
  rw [hμ x]
  have : IsProbabilityMeasure μ := F.probability_one
  rw [ae_iff] at hae'
  set s := {ω | BramsonQueueing.Fluid.occupation p A x ω = ⊤}
  change μ sᶜ = 0 at hae'
  apply le_antisymm prob_le_one
  have h1 := measure_union_le (μ := μ) s sᶜ
  rw [Set.union_compl_self, measure_univ, hae', add_zero] at h1
  exact h1
