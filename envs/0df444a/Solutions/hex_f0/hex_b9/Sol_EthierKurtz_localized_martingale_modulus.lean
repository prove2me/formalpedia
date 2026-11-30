-- Prove2me | solution 1 for EthierKurtz.localized_martingale_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:27:19.044514+00:00
-- url     : https://prove2.me/submissions/14ab5197-3562-49b7-9573-d5ab4b431bfc

import Theorems.hex_7c.hex_bb.Thm_EthierKurtz_rightCont_martingale_modulus
import Theorems.hex_77.hex_8b.Thm_EthierKurtz_cadlag_grid_increment_jump
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.LMM

noncomputable def dy (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌈(u : ℝ) * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k
noncomputable def fl (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊(u : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k

lemma fl_le (k : ℕ) (t : ℝ≥0) : fl k t ≤ t := by
  rw [fl, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma dy_le_iff (k : ℕ) (x t : ℝ≥0) : dy k x ≤ t ↔ x ≤ fl k t := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [dy, fl, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ h2, le_div_iff₀ h2]
  constructor
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := Nat.le_floor h
    calc (x : ℝ) * 2 ^ k ≤ ⌈(x : ℝ) * 2 ^ k⌉₊ := Nat.le_ceil _
      _ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ :=
      Nat.ceil_le.2 h
    calc (⌈(x : ℝ) * 2 ^ k⌉₊ : ℝ) ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
      _ ≤ (t : ℝ) * 2 ^ k := Nat.floor_le (by positivity)

lemma le_dy (k : ℕ) (x : ℝ≥0) : x ≤ dy k x := by
  rw [dy, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dy_tendsto (u : ℝ≥0) :
    Tendsto (fun m : ℕ => dy m u) atTop (𝓝[Set.Ici u] u) := by
  have hle : ∀ m, (dy m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [dy]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (le_dy · u)⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => NNReal.coe_le_coe.2 (le_dy m u)) hle
  have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using this

noncomputable def dyT (k : ℕ) (τ : WithTop ℝ≥0) : WithTop ℝ≥0 := τ.map (dy k)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma isStoppingTime_dyT {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) : IsStoppingTime ℱ (fun ω => dyT k (τ ω)) := by
  intro t
  have : {ω | dyT k (τ ω) ≤ (t : WithTop ℝ≥0)} = {ω | τ ω ≤ (fl k t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dyT]
    cases τ ω with
    | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
    | coe x =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact dy_le_iff k x t
  rw [this]
  exact ℱ.mono (fl_le k t) _ (hτ (fl k t))

lemma countable_range_dyT (k : ℕ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    (Set.range (fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0))).Countable := by
  have hS : (({(t : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) ∪
      Set.range (fun j : ℕ => (((j : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0))).Countable :=
    (Set.countable_singleton _).union (Set.countable_range _)
  refine hS.mono ?_
  rintro _ ⟨ω, rfl⟩
  simp only [dyT]
  cases τ ω with
  | top => left; simp only [WithTop.map_top, Set.mem_singleton_iff]; exact min_eq_right le_top
  | coe x =>
    simp only [WithTop.map_coe]
    rcases le_total (dy k x) t with h | h
    · right
      refine ⟨⌈(x : ℝ) * 2 ^ k⌉₊, ?_⟩
      rw [min_eq_left (by exact_mod_cast h)]
      rfl
    · left
      rw [min_eq_right (by exact_mod_cast h)]
      rfl

lemma untopA_eq_iff_of_le {a : WithTop ℝ≥0} {t i : ℝ≥0} (ha : a ≤ t) :
    a.untopA = i ↔ a = (i : WithTop ℝ≥0) := by
  cases a with
  | top => exact absurd ha (by simp only [top_le_iff, WithTop.coe_ne_top, not_false_eq_true])
  | coe x => exact ⟨fun h => by rw [← h]; rfl, fun h => by
      rw [WithTop.coe_eq_coe.1 h]; rfl⟩

lemma measurable_comp_countable {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    (g : ℝ≥0 → Ω → β) (σ : Ω → ℝ≥0) (hcount : (Set.range σ).Countable)
    (hσ : ∀ i, MeasurableSet[m] {ω | σ ω = i}) (hg : ∀ i ∈ Set.range σ, Measurable[m] (g i)) :
    Measurable[m] (fun ω => g (σ ω) ω) := by
  intro S hS
  have : (fun ω => g (σ ω) ω) ⁻¹' S = ⋃ i ∈ Set.range σ, {ω | σ ω = i} ∩ (g i) ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h; exact ⟨σ ω, ⟨ω, rfl⟩, rfl, h⟩
    · rintro ⟨i, _, h1, h2⟩; rw [h1]; exact h2
  rw [this]
  exact MeasurableSet.biUnion hcount fun i hi => (hσ i).inter (hg i hi hS)

/-- stopped processes of right-continuous adapted real processes are adapted -/
lemma stopped_adapted {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t, Measurable[ℱ t] (N t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable[ℱ t] (stoppedProcess N τ t) := by
  have hk : ∀ k, Measurable[ℱ t] (stoppedProcess N (fun ω => dyT k (τ ω)) t) := by
    intro k
    set ρ : Ω → WithTop ℝ≥0 := fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0)
    have hρ : IsStoppingTime ℱ ρ := (isStoppingTime_dyT hτ k).min_const t
    have hc : (Set.range ρ).Countable := countable_range_dyT k τ t
    have hρle : ∀ ω, ρ ω ≤ t := fun ω => min_le_right _ _
    have e : stoppedProcess N (fun ω => dyT k (τ ω)) t = fun ω => N (ρ ω).untopA ω := by
      funext ω; simp only [stoppedProcess, ρ, min_comm]
    rw [e]
    refine measurable_comp_countable N (fun ω => (ρ ω).untopA)
      (hc.image _ |>.mono (by rintro _ ⟨ω, rfl⟩; exact ⟨ρ ω, ⟨ω, rfl⟩, rfl⟩)) (fun i => ?_)
      (fun i hi => ?_)
    · by_cases hit : i ≤ t
      · have : {ω | (ρ ω).untopA = i} = {ω | ρ ω = (i : WithTop ℝ≥0)} := by
          ext ω; exact untopA_eq_iff_of_le (hρle ω)
        rw [this]
        exact ℱ.mono hit _ (hρ.measurableSet_eq_of_countable_range hc i)
      · have : {ω | (ρ ω).untopA = i} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          rw [untopA_eq_iff_of_le (hρle ω)] at h
          have := hρle ω
          rw [h] at this
          exact hit (by exact_mod_cast this)
        rw [this]; exact @MeasurableSet.empty _ (ℱ t)
    · obtain ⟨ω, rfl⟩ := hi
      have hle : (ρ ω).untopA ≤ t := by
        have h1 := hρle ω
        cases h : ρ ω with
        | top => rw [h] at h1; exact absurd h1 (by simp only [top_le_iff, WithTop.coe_ne_top,
            not_false_eq_true])
        | coe x => rw [h] at h1; exact_mod_cast h1
      exact (hN _).mono (ℱ.mono hle) le_rfl
  refine @measurable_of_tendsto_metrizable Ω ℝ (ℱ t) _ _ _ _ _ _ hk (tendsto_pi_nhds.2 fun ω => ?_)
  cases h : τ ω with
  | top =>
    have : ∀ k, stoppedProcess N (fun ω => dyT k (τ ω)) t ω = stoppedProcess N τ t ω := by
      intro k
      simp only [stoppedProcess, dyT, h, WithTop.map_top]
    simp only [this]
    exact tendsto_const_nhds
  | coe x =>
    have e1 : ∀ k, stoppedProcess N (fun ω => dyT k (τ ω)) t ω = N (min t (dy k x)) ω := by
      intro k
      simp only [stoppedProcess, dyT, h, WithTop.map_coe]
      rw [← WithTop.coe_min]; rfl
    have e2 : stoppedProcess N τ t ω = N (min t x) ω := by
      simp only [stoppedProcess, h]
      rw [← WithTop.coe_min]; rfl
    simp only [e1, e2]
    have hm : Tendsto (fun k => min t (dy k x)) atTop (𝓝[Set.Ici (min t x)] (min t x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
        (min_le_min_left t (le_dy k x) : min t x ≤ min t (dy k x))⟩
      exact ((continuous_const.min continuous_id).tendsto x).comp
        ((dy_tendsto x).mono_right nhdsWithin_le_nhds)
    exact (hrc ω (min t x)).tendsto.comp hm

/-- stopped càdlàg processes are càdlàg -/
lemma stopped_cadlag {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    (hXpath : HasCadlagPaths X) (τ : Ω → WithTop ℝ≥0) :
    HasCadlagPaths (stoppedProcess X τ) := by
  intro w
  cases h : τ w with
  | top =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X s w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X s w
      rw [h, min_top_right]; rfl
    rw [this]
    exact hXpath w
  | coe x =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X (min s x) w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X (min s x) w
      rw [h, ← WithTop.coe_min]; rfl
    rw [this]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · exact ContinuousWithinAt.comp (f := fun s => min s x) (g := fun u => X u w)
        ((hXpath w).1 (min v x))
        ((Continuous.min continuous_id continuous_const :
          Continuous fun v' : ℝ≥0 => min v' x).continuousWithinAt)
        (fun v' (hv' : v ≤ v') => (min_le_min_right x hv' : min v x ≤ min v' x))
    · by_cases hvx : v ≤ x
      · obtain ⟨a, ha⟩ := (hXpath w).2 v hv
        refine ⟨a, ha.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v' hv'
        show X v' w = X (min v' x) w
        rw [min_eq_left (le_trans (le_of_lt hv') hvx)]
      · push Not at hvx
        refine ⟨X x w, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hvx] with v' hv'
        show X x w = X (min v' x) w
        rw [min_eq_right hv'.1.le]


lemma stopped_of_le {β : Type*} (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess X τ t ω = X t ω := by
  simp only [stoppedProcess, min_eq_left h]; rfl

lemma stopped_of_ge {β : Type*} (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t θ : ℝ≥0)
    (hθ : τ ω = θ) (h : θ ≤ t) : stoppedProcess X τ t ω = X θ ω := by
  simp only [stoppedProcess, hθ, min_eq_right (WithTop.coe_le_coe.2 h)]; rfl

lemma leftLim_stopped_of_le (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (ht : 0 < t) (htτ : (t : WithTop ℝ≥0) ≤ τ ω)
    (hll : ∃ a, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 a)) :
    Function.leftLim (fun s => stoppedProcess X τ s ω) t = Function.leftLim (fun s => X s ω) t := by
  obtain ⟨a, ha⟩ := hll
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [leftLim_eq_of_tendsto ha]
  refine leftLim_eq_of_tendsto (ha.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (stopped_of_le X τ ω s ((WithTop.coe_lt_coe.2 hs).le.trans htτ)).symm

lemma leftLim_stopped_of_gt (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t θ : ℝ≥0)
    (hθ : τ ω = θ) (h : θ < t) :
    Function.leftLim (fun s => stoppedProcess X τ s ω) t = stoppedProcess X τ t ω := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨θ, h⟩
  rw [stopped_of_ge X τ ω t θ hθ h.le]
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT h] with s hs
  exact (stopped_of_ge X τ ω s θ hθ hs.1.le).symm

lemma norm_lt_of_lt_exit {d : ℕ} (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω)
    (w : ℝ≥0) (hw : (w : WithTop ℝ≥0) < diffusionExit Y r ω) : ‖Y w ω‖ < r := by
  by_contra h
  push Not at h
  have : diffusionExit Y r ω ≤ w := sInf_le ⟨w, rfl, Or.inl h⟩
  exact absurd hw (not_lt.2 this)

/-- bound on a càdlàg real path at the first time it may reach level `γ` -/
lemma abs_le_of_lt_before (R : ℝ≥0 → ℝ) (u : ℝ≥0) (hu : 0 < u) {γ : ℝ}
    (hlt : ∀ w < u, |R w| < γ) (hll : ∃ a, Tendsto R (𝓝[<] u) (𝓝 a)) :
    |Function.leftLim R u| ≤ γ := by
  obtain ⟨a, ha⟩ := hll
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  rw [leftLim_eq_of_tendsto ha]
  refine le_of_tendsto (ha.abs) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hlt w hw).le

lemma tendsto_real_localizing {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence ℱ σ P) (T : ℝ≥0) :
    Tendsto (fun m => P.real {ω | σ m ω < T}) atTop (𝓝 0) := by
  set W : ℕ → Set Ω := fun n => ⋃ m, ⋃ (_ : n ≤ m), {ω | σ m ω < T}
  have hWanti : Antitone W := by
    intro n n' h ω hω
    simp only [W, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h'⟩ := hω; exact ⟨m, h.trans hm, h'⟩
  have hWm : ∀ n, MeasurableSet (W n) := fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => ℱ.le _ _ ((hσ.isStoppingTime m).measurableSet_lt T)
  have hnull : P (⋂ n, W n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hσ.tendsto_top)
    intro ω hω
    simp only [Set.mem_iInter, W, Set.mem_iUnion] at hω
    simp only [Set.mem_ofPred_eq]
    intro ht
    obtain ⟨n, hn⟩ := eventually_atTop.1
      (ht.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T)))
    obtain ⟨m, hm, hm'⟩ := hω n
    exact absurd (hn m hm) (not_lt.2 hm'.le)
  have t1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hWm n).nullMeasurableSet) hWanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at t1
  have t2 : Tendsto (fun n => P.real (W n)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp t1
    simpa [Function.comp_def, measureReal_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2
    (fun n => measureReal_nonneg) (fun n => measureReal_mono (μ := P) (fun ω hω => ?_)
      (measure_ne_top _ _))
  simp only [W, Set.mem_iUnion]; exact ⟨n, le_rfl, hω⟩

lemma tendsto_real_abs_gt {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) : Tendsto (fun m : ℕ => P.real {ω | (m : ℝ) < |f ω|}) atTop (𝓝 0) := by
  set W : ℕ → Set Ω := fun m => {ω | (m : ℝ) < |f ω|}
  have hWanti : Antitone W := by
    intro n n' h ω hω
    simp only [W, Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast h) hω
  have hWm : ∀ n, MeasurableSet (W n) := fun n =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hempty : (⋂ n, W n) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, W, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := exists_nat_ge |f ω|
    exact absurd (h n) (not_lt.2 hn)
  have t1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hWm n).nullMeasurableSet) hWanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at t1
  have := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp t1
  simpa [Function.comp_def, measureReal_def, W] using this


lemma martingale_indicator {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {F : Set Ω} (hF : MeasurableSet[ℱ 0] F) :
    Martingale (fun t => F.indicator (N t)) ℱ P := by
  refine ⟨fun t => (hN.1 t).indicator (ℱ.mono zero_le _ hF), fun i j hij => ?_⟩
  refine (condExp_indicator (hN.integrable j) (ℱ.mono zero_le _ hF)).trans ?_
  filter_upwards [hN.2 i j hij] with ω h
  simp only [Set.indicator]
  split_ifs <;> simp [h]

lemma measurableSet_freq_grid (x : ℝ≥0 → Ω → ℝ) (hx : ∀ t, Measurable (x t)) (T' : ℝ≥0)
    (ε' : ℝ) : MeasurableSet {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T' ∧
      ε' ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) ω - x ((k : ℝ≥0) / 2 ^ m) ω|} := by
  have : {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T' ∧
      ε' ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) ω - x ((k : ℝ≥0) / 2 ^ m) ω|} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋃ (_ : n ≤ m), ⋃ k : ℕ, {ω | ((k : ℝ≥0) + 1) / 2 ^ m ≤ T' ∧
        ε' ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) ω - x ((k : ℝ≥0) / 2 ^ m) ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, frequently_atTop, Set.mem_iInter, Set.mem_iUnion,
      exists_prop]
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun k => ?_
  by_cases hk : ((k : ℝ≥0) + 1) / 2 ^ m ≤ T'
  · simp only [hk, true_and]
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hx _).sub (hx _)))
  · simp [hk]


theorem lmm (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (U V Q I : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable[ℱ t] (U t)) (hV : ∀ t, Measurable[ℱ t] (V t))
    (hQ : ∀ t, Measurable[ℱ t] (Q t)) (hI : ∀ t, Measurable[ℱ t] (I t))
    (hUpath : HasCadlagPaths U) (hVpath : HasCadlagPaths V) (hQpath : HasCadlagPaths Q)
    (hIcont : ∀ ω, Continuous (fun t => I t ω))
    (hM : IsSourceLocalMartingale P ℱ (fun t ω => U t ω - V t ω))
    (hMM : IsSourceLocalMartingale P ℱ (fun t ω => (U t ω - V t ω) ^ 2 - Q t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (hI0 : ∀ ω, I 0 ω = 0)
    (hIinc : ∀ ω (s t : ℝ≥0), s ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      0 ≤ I t ω - I s ω ∧ I t ω - I s ω ≤ c * ((t : ℝ) - s))
    (hJU : expectedStoppedMaxJump P U 2 T τ ≠ ∞) (hJV : expectedStoppedMaxJump P V 2 T τ ≠ ∞)
    (hJQ : expectedStoppedMaxJump P Q 1 T τ ≠ ∞)
    (γ : ℝ) (hγ : 0 < γ) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      5 * ε ≤ |stoppedProcess (fun t ω => U t ω - V t ω) τ s ω -
        stoppedProcess (fun t ω => U t ω - V t ω) τ t ω|} ≤
      P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ γ / 2 ≤ |Q t ω - I t ω|} +
      4 / ε ^ 2 * ((expectedStoppedMaxJump P U 2 T τ).toReal +
        (expectedStoppedMaxJump P V 2 T τ).toReal) +
      (c * (T + 2) + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / (K * ε ^ 2) +
      K * (2 * c * δ + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / ε ^ 2 := by
  classical
  set M : ℝ≥0 → Ω → ℝ := fun t ω => U t ω - V t ω with hMdef
  set jU : Ω → ℝ≥0∞ := fun ω => ⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (‖U t.val ω - Function.leftLim (fun s => U s ω) t.val‖ ^ 2) with hjUdef
  set jV : Ω → ℝ≥0∞ := fun ω => ⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (‖V t.val ω - Function.leftLim (fun s => V s ω) t.val‖ ^ 2) with hjVdef
  set jQ : Ω → ℝ≥0∞ := fun ω => ⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (‖Q t.val ω - Function.leftLim (fun s => Q s ω) t.val‖ ^ 1) with hjQdef
  have ejU : expectedStoppedMaxJump P U 2 T τ = ∫⁻ ω, jU ω ∂P := rfl
  have ejV : expectedStoppedMaxJump P V 2 T τ = ∫⁻ ω, jV ω ∂P := rfl
  have ejQ : expectedStoppedMaxJump P Q 1 T τ = ∫⁻ ω, jQ ω ∂P := rfl
  rw [ejU, ejV, ejQ]
  replace hJU : ∫⁻ ω, jU ω ∂P ≠ ∞ := hJU
  replace hJV : ∫⁻ ω, jV ω ∂P ≠ ∞ := hJV
  replace hJQ : ∫⁻ ω, jQ ω ∂P ≠ ∞ := hJQ
  have hjQle : ∀ ω (u : ℝ≥0), 0 < u → u ≤ T → (u : WithTop ℝ≥0) ≤ τ ω →
      ENNReal.ofReal |Q u ω - Function.leftLim (fun s => Q s ω) u| ≤ jQ ω := by
    intro ω u hu huT huτ
    refine le_iSup_of_le (⟨u, hu, huT, huτ⟩ :
      {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω}) ?_
    simp [Real.norm_eq_abs]
  set κ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (2 * γ) + jQ ω with hκdef
  have hκint : ∫⁻ ω, κ ω ∂P = ENNReal.ofReal (2 * γ) + ∫⁻ ω, jQ ω ∂P := by
    rw [lintegral_add_left measurable_const]; simp
  have hκfin : ∫⁻ ω, κ ω ∂P ≠ ∞ := by
    rw [hκint]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hJQ⟩
  have hκ0 : (∫⁻ ω, κ ω ∂P).toReal = 2 * γ + (∫⁻ ω, jQ ω ∂P).toReal := by
    rw [hκint, ENNReal.toReal_add ENNReal.ofReal_ne_top hJQ, ENNReal.toReal_ofReal (by linarith)]
  -- paths
  have hMpath : HasCadlagPaths M := by
    intro ω
    refine ⟨fun t => ((hUpath ω).1 t).sub ((hVpath ω).1 t), fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := (hUpath ω).2 t ht
    obtain ⟨b, hb⟩ := (hVpath ω).2 t ht
    exact ⟨a - b, ha.sub hb⟩
  have hYpath : HasCadlagPaths (fun t ω => M t ω ^ 2 - Q t ω) := by
    intro ω
    refine ⟨fun t => (((hMpath ω).1 t).pow 2).sub ((hQpath ω).1 t), fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := (hMpath ω).2 t ht
    obtain ⟨b, hb⟩ := (hQpath ω).2 t ht
    exact ⟨a ^ 2 - b, (ha.pow 2).sub hb⟩
  -- the discrepancy process and its exit time
  set Rt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω => EuclideanSpace.single 0 (Q t ω - I t ω) with hRtdef
  have hRnorm : ∀ t ω, ‖Rt t ω‖ = |Q t ω - I t ω| := by
    intro t ω; simp [Rt]
  have hsingle : Continuous (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x :
      EuclideanSpace ℝ (Fin 1))) := by
    refine Metric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun a h => ?_⟩
    rw [dist_eq_norm, EuclideanSpace.single, EuclideanSpace.single, ← PiLp.single_sub,
      PiLp.norm_single]
    simpa [dist_eq_norm] using h
  have hRad : ∀ t, Measurable[ℱ t] (Rt t) := fun t =>
    hsingle.measurable.comp ((hQ t).sub (hI t))
  have hRpath : HasCadlagPaths Rt := by
    intro ω
    refine ⟨fun t => hsingle.continuousAt.comp_continuousWithinAt
      (((hQpath ω).1 t).sub ((hIcont ω).continuousWithinAt)), fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := (hQpath ω).2 t ht
    exact ⟨_, (hsingle.tendsto _).comp (ha.sub
      (((hIcont ω).tendsto t).mono_left nhdsWithin_le_nhds))⟩
  set ρA := diffusionExit Rt γ with hρAdef
  have hρA : IsStoppingTime ℱ ρA := diffusionExit_isStoppingTime ℱ Rt hRad hRpath γ
  obtain ⟨σ, hσloc, hσmart⟩ := hM
  obtain ⟨σ', hσ'loc, hσ'mart⟩ := hMM
  set E := {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      5 * ε ≤ |stoppedProcess M τ s ω - stoppedProcess M τ t ω|} with hEdef
  set RA := {ω | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ γ / 2 ≤ |Q t ω - I t ω|}
    with hRAdef
  set RHS := P.real RA + 4 / ε ^ 2 * ((∫⁻ ω, jU ω ∂P).toReal + (∫⁻ ω, jV ω ∂P).toReal) +
      (c * (T + 2) + (2 * γ + (∫⁻ ω, jQ ω ∂P).toReal)) / (K * ε ^ 2) +
      K * (2 * c * δ + (2 * γ + (∫⁻ ω, jQ ω ∂P).toReal)) / ε ^ 2 with hRHS
  have claim : ∀ m : ℕ, P.real E ≤ RHS + (P.real {ω | σ m ω < T} + P.real {ω | σ' m ω < T} +
      P.real {ω | (m : ℝ) < |Q 0 ω|}) := by
    intro m
    set θ : Ω → WithTop ℝ≥0 := fun ω =>
      min (min (min (min (τ ω) (T : WithTop ℝ≥0)) (ρA ω)) (σ m ω)) (σ' m ω) with hθdef
    have hθ : IsStoppingTime ℱ θ :=
      (((hτ.min (isStoppingTime_const ℱ T)).min hρA).min (hσloc.isStoppingTime m)).min
        (hσ'loc.isStoppingTime m)
    have hθτ : ∀ ω, θ ω ≤ τ ω := fun ω =>
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hθT : ∀ ω, θ ω ≤ T := fun ω =>
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hθρ : ∀ ω, θ ω ≤ ρA ω := fun ω =>
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hθσ : θ ≤ σ m := fun ω => (min_le_left _ _).trans (min_le_right _ _)
    have hθσ' : θ ≤ σ' m := fun ω => min_le_right _ _
    -- finite value of θ
    have hθfin : ∀ ω, θ ω = ((θ ω).untopA : WithTop ℝ≥0) := by
      intro ω
      have := hθT ω
      cases h : θ ω with
      | top => rw [h] at this; exact absurd this (WithTop.not_top_le_coe T)
      | coe x => rfl
    have hθ0T : ∀ ω, (θ ω).untopA ≤ T := fun ω => by
      have := hθT ω; rw [hθfin ω] at this; exact_mod_cast this
    have hθ0τ : ∀ ω, (((θ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := fun ω => by
      rw [← hθfin ω]; exact hθτ ω
    -- the stopped processes
    set F : Set Ω := {ω | |Q 0 ω| ≤ m} with hFdef
    have hF : MeasurableSet[ℱ 0] F :=
      measurableSet_le (continuous_abs.measurable.comp (hQ 0)) measurable_const
    set N : ℝ≥0 → Ω → ℝ := stoppedProcess M θ with hNdef
    set Q' : ℝ≥0 → Ω → ℝ := stoppedProcess Q θ with hQ'def
    have hNmart : Martingale N ℱ P := by
      have h1 := rightCont_martingale_stopped P ℱ (stoppedProcess M (σ m)) (hσmart m)
        (fun ω t => (stopped_cadlag hMpath (σ m) ω).1 t) θ hθ
      rwa [stoppedProcess_stoppedProcess_of_le_right hθσ] at h1
    have hYmart : Martingale (fun t ω => N t ω ^ 2 - Q' t ω) ℱ P := by
      have h1 := rightCont_martingale_stopped P ℱ
        (stoppedProcess (fun t ω => M t ω ^ 2 - Q t ω) (σ' m)) (hσ'mart m)
        (fun ω t => (stopped_cadlag hYpath (σ' m) ω).1 t) θ hθ
      rw [stoppedProcess_stoppedProcess_of_le_right hθσ'] at h1
      exact h1
    set N' : ℝ≥0 → Ω → ℝ := fun t => F.indicator (N t) with hN'def
    set Q'' : ℝ≥0 → Ω → ℝ := fun t => F.indicator (Q' t) with hQ''def
    have hN'mart : Martingale N' ℱ P := martingale_indicator hNmart hF
    have hY'eq : (fun t ω => N' t ω ^ 2 - Q'' t ω) =
        fun t => F.indicator (fun ω => N t ω ^ 2 - Q' t ω) := by
      funext t ω; by_cases h : ω ∈ F <;> simp [N', Q'', h]
    have hY'mart : Martingale (fun t ω => N' t ω ^ 2 - Q'' t ω) ℱ P := by
      rw [hY'eq]; exact martingale_indicator hYmart hF
    -- pathwise facts
    have hQval : ∀ ω t, Q' t ω = Q (min t (θ ω).untopA) ω := by
      intro ω t
      simp only [Q', stoppedProcess]
      rw [hθfin ω, ← WithTop.coe_min]; rfl
    have hRlt : ∀ ω (w : ℝ≥0), (w : WithTop ℝ≥0) < θ ω → |Q w ω - I w ω| < γ := by
      intro ω w hw
      rw [← hRnorm]
      exact norm_lt_of_lt_exit Rt γ ω w (lt_of_lt_of_le hw (hθρ ω))
    have hRle : ∀ ω (u : ℝ≥0), 0 < u → (u : WithTop ℝ≥0) ≤ θ ω →
        |Q u ω - I u ω| ≤ γ + |Q u ω - Function.leftLim (fun s => Q s ω) u| := by
      intro ω u hu huθ
      obtain ⟨a, ha⟩ := (hQpath ω).2 u hu
      have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
      have hL : Function.leftLim (fun s => Q s ω) u = a := leftLim_eq_of_tendsto ha
      have hb := abs_le_of_lt_before (fun s => Q s ω - I s ω) u hu
        (fun w hw => hRlt ω w (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hw) huθ))
        ⟨a - I u ω, ha.sub (((hIcont ω).tendsto u).mono_left nhdsWithin_le_nhds)⟩
      rw [leftLim_eq_of_tendsto (ha.sub (((hIcont ω).tendsto u).mono_left
        nhdsWithin_le_nhds))] at hb
      rw [hL]
      calc |Q u ω - I u ω| = |(Q u ω - a) + (a - I u ω)| := by ring_nf
        _ ≤ |Q u ω - a| + |a - I u ω| := abs_add_le _ _
        _ ≤ _ := by linarith
    -- compensator bound
    have hbound : ∀ ω (s t : ℝ≥0), s ≤ t →
        ENNReal.ofReal (Q'' t ω - Q'' s ω) ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + κ ω := by
      intro ω s t hst
      by_cases hω : ω ∉ F
      · simp [Q'', hω]
      push Not at hω
      simp only [Q'', Set.indicator_of_mem hω, hQval]
      set θ0 := (θ ω).untopA
      set u := min s θ0
      set v := min t θ0
      have huv : u ≤ v := min_le_min_right _ hst
      rcases huv.eq_or_lt with he | hlt
      · rw [he, sub_self, ENNReal.ofReal_zero]; exact zero_le
      have hvθ : (v : WithTop ℝ≥0) ≤ θ ω := by
        rw [hθfin ω]; exact WithTop.coe_le_coe.2 (min_le_right _ _)
      have huθ : (u : WithTop ℝ≥0) < θ ω := lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) hvθ
      have hvpos : 0 < v := lt_of_le_of_lt zero_le hlt
      have hvτ : (v : WithTop ℝ≥0) ≤ τ ω := hvθ.trans (hθτ ω)
      have hvT : v ≤ T := (min_le_right _ _).trans (hθ0T ω)
      have hI1 := (hIinc ω u v hlt.le hvτ).2
      have hR1 := hRle ω v hvpos hvθ
      have hR2 := hRlt ω u huθ
      have hvu : (v : ℝ) - u ≤ (t : ℝ) - s := by
        simp only [v, u, NNReal.coe_min]
        rcases le_total (t : ℝ) θ0 with h1 | h1 <;> rcases le_total (s : ℝ) θ0 with h2 | h2 <;>
          simp only [min_eq_left, min_eq_right, h1, h2] <;>
          (have : (s : ℝ) ≤ t := hst; linarith)
      have hmain : Q v ω - Q u ω ≤ c * ((t : ℝ) - s) + 2 * γ +
          |Q v ω - Function.leftLim (fun s => Q s ω) v| := by
        have h1 : Q v ω - Q u ω = (I v ω - I u ω) + (Q v ω - I v ω) - (Q u ω - I u ω) := by ring
        have h2 := le_abs_self (Q v ω - I v ω)
        have h3 := neg_abs_le (Q u ω - I u ω)
        have h4 : c * ((v : ℝ) - u) ≤ c * ((t : ℝ) - s) := mul_le_mul_of_nonneg_left hvu hc
        linarith
      calc ENNReal.ofReal (Q v ω - Q u ω)
          ≤ ENNReal.ofReal (c * ((t : ℝ) - s) + 2 * γ +
              |Q v ω - Function.leftLim (fun s => Q s ω) v|) := ENNReal.ofReal_le_ofReal hmain
        _ ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + ENNReal.ofReal (2 * γ) +
              ENNReal.ofReal |Q v ω - Function.leftLim (fun s => Q s ω) v| :=
            (ENNReal.ofReal_add_le).trans (by gcongr; exact ENNReal.ofReal_add_le)
        _ ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + κ ω := by
            rw [add_assoc]
            show _ ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + (ENNReal.ofReal (2 * γ) + jQ ω)
            gcongr
            exact hjQle ω v hvpos hvT hvτ
    -- integrability of `Q''` and square integrability of `N'`
    have hQ''meas : ∀ t, Measurable (Q'' t) := by
      intro t
      have e : Q'' t = fun ω => N' t ω ^ 2 - (N' t ω ^ 2 - Q'' t ω) := by funext ω; ring
      rw [e]
      exact (((hN'mart.1 t).measurable.mono (ℱ.le t) le_rfl).pow_const 2).sub
        ((hY'mart.1 t).measurable.mono (ℱ.le t) le_rfl)
    have hQ''int : ∀ t, Integrable (Q'' t) P := by
      intro t
      refine ⟨(hQ''meas t).aestronglyMeasurable, ?_⟩
      have hle : ∀ ω, ‖Q'' t ω‖ₑ ≤ ENNReal.ofReal (m + c * T + γ) + jQ ω := by
        intro ω
        rw [Real.enorm_eq_ofReal_abs]
        by_cases hω : ω ∉ F
        · simp [Q'', hω]
        push Not at hω
        simp only [Q'', Set.indicator_of_mem hω, hQval]
        set u := min t (θ ω).untopA
        have huθ : (u : WithTop ℝ≥0) ≤ θ ω := by
          rw [hθfin ω]; exact WithTop.coe_le_coe.2 (min_le_right _ _)
        have huT : u ≤ T := (min_le_right _ _).trans (hθ0T ω)
        have huτ : (u : WithTop ℝ≥0) ≤ τ ω := huθ.trans (hθτ ω)
        have hTn : (0 : ℝ) ≤ c * T := mul_nonneg hc T.2
        rcases (zero_le : (0 : ℝ≥0) ≤ u).eq_or_lt with h0 | hpos
        · rw [← h0]
          refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          have : |Q 0 ω| ≤ m := hω
          linarith
        · have hR := hRle ω u hpos huθ
          have hIu := hIinc ω 0 u zero_le huτ
          rw [hI0] at hIu
          have huT' : (u : ℝ) ≤ T := huT
          have hIb : |I u ω| ≤ c * T := by
            rw [abs_of_nonneg (by linarith [hIu.1])]
            nlinarith [hIu.2]
          have hmain : |Q u ω| ≤ (m + c * T + γ) +
              |Q u ω - Function.leftLim (fun s => Q s ω) u| := by
            have : |Q u ω| ≤ |I u ω| + |Q u ω - I u ω| := by
              calc |Q u ω| = |I u ω + (Q u ω - I u ω)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            linarith
          calc ENNReal.ofReal |Q u ω| ≤ ENNReal.ofReal ((m + c * T + γ) +
                |Q u ω - Function.leftLim (fun s => Q s ω) u|) := ENNReal.ofReal_le_ofReal hmain
            _ ≤ _ := ENNReal.ofReal_add_le.trans (by gcongr; exact hjQle ω u hpos huT huτ)
      calc ∫⁻ ω, ‖Q'' t ω‖ₑ ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (m + c * T + γ) + jQ ω) ∂P :=
            lintegral_mono hle
        _ = ENNReal.ofReal (m + c * T + γ) + ∫⁻ ω, jQ ω ∂P := by
            rw [lintegral_add_left measurable_const]; simp
        _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hJQ.lt_top⟩
    have hN'2 : ∀ t, MemLp (N' t) 2 P := by
      intro t
      refine (memLp_two_iff_integrable_sq
        ((hN'mart.1 t).measurable.mono (ℱ.le t) le_rfl).aestronglyMeasurable).2 ?_
      have := (hY'mart.integrable t).add (hQ''int t)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp
    have hN'rc : ∀ ω t, ContinuousWithinAt (fun u => N' u ω) (Set.Ici t) t := by
      intro ω t
      by_cases hω : ω ∈ F
      · simp only [N', Set.indicator_of_mem hω]
        exact (stopped_cadlag hMpath θ ω).1 t
      · simp only [N', Set.indicator_of_notMem hω]
        exact continuousWithinAt_const
    -- the continuous-time estimate
    have hcmm := EthierKurtz.rightCont_martingale_modulus P ℱ N' Q'' hN'mart hN'2 hY'mart hN'rc
      c hc κ hκfin hbound T δ hδ K hK ε hε
    rw [hκ0] at hcmm
    -- jump terms
    set ΛX : (ℝ≥0 → Ω → ℝ) → Set Ω := fun X => {ω | ∃ᶠ m in atTop, ∃ k : ℕ,
      ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧ ε / 2 ≤ |stoppedProcess X θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
        stoppedProcess X θ ((k : ℝ≥0) / 2 ^ m) ω|} with hΛX
    have hΛsplit : {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N' (((k : ℝ≥0) + 1) / 2 ^ m) ω - N' ((k : ℝ≥0) / 2 ^ m) ω|} ⊆ ΛX U ∪ ΛX V := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases hFω : ω ∈ F
      · have : ∃ᶠ m in atTop, (∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
            ε / 2 ≤ |stoppedProcess U θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess U θ ((k : ℝ≥0) / 2 ^ m) ω|) ∨
            (∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
            ε / 2 ≤ |stoppedProcess V θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess V θ ((k : ℝ≥0) / 2 ^ m) ω|) := by
          refine hω.mono fun m ⟨k, hk1, hk2⟩ => ?_
          simp only [N', Set.indicator_of_mem hFω] at hk2
          change ε ≤ |(stoppedProcess U θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess V θ (((k : ℝ≥0) + 1) / 2 ^ m) ω) -
            (stoppedProcess U θ ((k : ℝ≥0) / 2 ^ m) ω -
              stoppedProcess V θ ((k : ℝ≥0) / 2 ^ m) ω)| at hk2
          by_contra hcon
          push Not at hcon
          obtain ⟨h1, h2⟩ := hcon
          have := h1 k hk1
          have := h2 k hk1
          have : |(stoppedProcess U θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess V θ (((k : ℝ≥0) + 1) / 2 ^ m) ω) -
            (stoppedProcess U θ ((k : ℝ≥0) / 2 ^ m) ω -
              stoppedProcess V θ ((k : ℝ≥0) / 2 ^ m) ω)| ≤
              |stoppedProcess U θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess U θ ((k : ℝ≥0) / 2 ^ m) ω| +
              |stoppedProcess V θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
              stoppedProcess V θ ((k : ℝ≥0) / 2 ^ m) ω| := by
            calc _ = |(stoppedProcess U θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
                  stoppedProcess U θ ((k : ℝ≥0) / 2 ^ m) ω) -
                  (stoppedProcess V θ (((k : ℝ≥0) + 1) / 2 ^ m) ω -
                  stoppedProcess V θ ((k : ℝ≥0) / 2 ^ m) ω)| := by ring_nf
              _ ≤ _ := abs_sub _ _
          linarith
        rcases frequently_or_distrib.1 this with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exfalso
        obtain ⟨m', k, -, hk⟩ := hω.exists
        simp only [N', Set.indicator_of_notMem hFω, sub_self, abs_zero] at hk
        linarith
    have hΛmeas : ∀ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[ℱ t] (X t)) → HasCadlagPaths X →
        MeasurableSet (ΛX X) := fun X hX hXp =>
      measurableSet_freq_grid (stoppedProcess X θ) (fun t =>
        (stopped_adapted hX (fun ω t => (hXp ω).1 t) hθ t).mono (ℱ.le t) le_rfl) (T + 1) (ε / 2)
    have hΛjump : ∀ X : ℝ≥0 → Ω → ℝ, HasCadlagPaths X → ∀ ω ∈ ΛX X, ∃ t : ℝ≥0, 0 < t ∧
        t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
        ε / 2 ≤ |X t ω - Function.leftLim (fun s => X s ω) t| := by
      intro X hXp ω hω
      obtain ⟨t, ht, htT, h⟩ := EthierKurtz.cadlag_grid_increment_jump
        (fun s => stoppedProcess X θ s ω) ((stopped_cadlag hXp θ ω).1)
        ((stopped_cadlag hXp θ ω).2) (T + 1) (ε / 2) (by linarith) hω
      by_cases htθ : t ≤ (θ ω).untopA
      · have htθ' : (t : WithTop ℝ≥0) ≤ θ ω := by rw [hθfin ω]; exact WithTop.coe_le_coe.2 htθ
        rw [stopped_of_le X θ ω t htθ', leftLim_stopped_of_le X θ ω t ht htθ'
          ((hXp ω).2 t ht)] at h
        exact ⟨t, ht, htθ.trans (hθ0T ω), (WithTop.coe_le_coe.2 htθ).trans (hθ0τ ω), h⟩
      · push Not at htθ
        rw [leftLim_stopped_of_gt X θ ω t _ (hθfin ω) htθ, sub_self, abs_zero] at h
        linarith
    have hmarkov : ∀ (S : Set Ω) (j : Ω → ℝ≥0∞), MeasurableSet S →
        (∀ ω ∈ S, ENNReal.ofReal ((ε / 2) ^ 2) ≤ j ω) → ∫⁻ ω, j ω ∂P ≠ ∞ →
        P.real S ≤ 4 / ε ^ 2 * (∫⁻ ω, j ω ∂P).toReal := by
      intro S j hS hj hfin
      have h1 : ENNReal.ofReal ((ε / 2) ^ 2) * P S ≤ ∫⁻ ω, j ω ∂P := by
        rw [← lintegral_indicator_const hS]
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ S
        · simp only [Set.indicator_of_mem hω]; exact hj ω hω
        · simp only [Set.indicator_of_notMem hω]; exact zero_le
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      have hε4 : 0 < (ε / 2) ^ 2 := by positivity
      rw [measureReal_def]
      calc (P S).toReal = ((ε / 2) ^ 2 * (P S).toReal) / (ε / 2) ^ 2 := by field_simp
        _ ≤ (∫⁻ ω, j ω ∂P).toReal / (ε / 2) ^ 2 := by gcongr
        _ = 4 / ε ^ 2 * (∫⁻ ω, j ω ∂P).toReal := by field_simp; ring
    have hΛU : P.real (ΛX U) ≤ 4 / ε ^ 2 * (∫⁻ ω, jU ω ∂P).toReal := by
      refine hmarkov _ _ (hΛmeas U hU hUpath) (fun ω hω => ?_) hJU
      obtain ⟨t, ht, htT, htτ, h⟩ := hΛjump U hUpath ω hω
      refine le_iSup_of_le (⟨t, ht, htT, htτ⟩ :
        {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω}) ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by linarith) h 2
    have hΛV : P.real (ΛX V) ≤ 4 / ε ^ 2 * (∫⁻ ω, jV ω ∂P).toReal := by
      refine hmarkov _ _ (hΛmeas V hV hVpath) (fun ω hω => ?_) hJV
      obtain ⟨t, ht, htT, htτ, h⟩ := hΛjump V hVpath ω hω
      refine le_iSup_of_le (⟨t, ht, htT, htτ⟩ :
        {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω}) ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by linarith) h 2
    have hΛN : P.real {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N' (((k : ℝ≥0) + 1) / 2 ^ m) ω - N' ((k : ℝ≥0) / 2 ^ m) ω|} ≤
        P.real (ΛX U) + P.real (ΛX V) :=
      (measureReal_mono hΛsplit (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    -- the original event
    set E' := {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) ≤ s + δ ∧
      5 * ε ≤ |N' t ω - N' s ω|} with hE'def
    have hEsub : E ⊆ (((E' ∪ {ω | σ m ω < T}) ∪ {ω | σ' m ω < T}) ∪ RA) ∪
        {ω | (m : ℝ) < |Q 0 ω|} := by
      rintro ω ⟨s, t, hsT, htT, hd, h5⟩
      by_contra hcon
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hcon
      obtain ⟨⟨⟨⟨hE', hA⟩, hB⟩, hRA⟩, hC⟩ := hcon
      have hFω : ω ∈ F := hC
      have hρ : min (τ ω) (T : WithTop ℝ≥0) ≤ ρA ω := by
        refine le_sInf ?_
        rintro _ ⟨s', rfl, hs'⟩
        by_contra hlt
        push Not at hlt
        have hs'T : s' ≤ T := WithTop.coe_le_coe.1 ((hlt.trans_le (min_le_right _ _)).le)
        have hs'τ : (s' : WithTop ℝ≥0) ≤ τ ω := (hlt.trans_le (min_le_left _ _)).le
        rcases hs' with h | ⟨hpos, h⟩
        · exact hRA ⟨s', hs'T, hs'τ, by rw [← hRnorm]; linarith⟩
        · obtain ⟨a, ha⟩ := (hRpath ω).2 s' hpos
          have : (𝓝[<] s').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
          rw [leftLim_eq_of_tendsto ha] at h
          have hev := ((continuous_norm.tendsto a).comp ha).eventually
            (lt_mem_nhds (by linarith : γ / 2 < ‖a‖))
          obtain ⟨w, hw1, hw2⟩ := (hev.and self_mem_nhdsWithin).exists
          simp only [Function.comp_apply] at hw1
          exact hRA ⟨w, (le_of_lt hw2).trans hs'T,
            ((WithTop.coe_lt_coe.2 hw2).le).trans hs'τ, by rw [← hRnorm]; exact hw1.le⟩
      have hθeq : θ ω = min (τ ω) T := by
        refine le_antisymm (le_min (hθτ ω) (hθT ω)) ?_
        exact le_min (le_min (le_min le_rfl hρ) ((min_le_right _ _).trans hA))
          ((min_le_right _ _).trans hB)
      have hNx : ∀ x : ℝ≥0, x ≤ T → N' x ω = stoppedProcess M τ x ω := by
        intro x hx
        simp only [N', Set.indicator_of_mem hFω, N, stoppedProcess]
        rw [hθeq, ← min_assoc, min_eq_left ((min_le_left _ _).trans (WithTop.coe_le_coe.2 hx))]
      apply hE'
      rw [NNReal.dist_eq] at hd
      rcases le_total s t with hst | hts
      · refine ⟨s, t, hst, htT, ?_, ?_⟩
        · have := abs_sub_comm (s : ℝ) t ▸ hd
          linarith [le_abs_self ((t : ℝ) - s)]
        · rw [hNx t htT, hNx s hsT, abs_sub_comm]; exact h5
      · refine ⟨t, s, hts, hsT, ?_, ?_⟩
        · linarith [le_abs_self ((s : ℝ) - t)]
        · rw [hNx s hsT, hNx t htT]; exact h5
    have hU1 := (measureReal_mono (μ := P) hEsub (measure_ne_top _ _))
    have hU2 := measureReal_union_le (μ := P) ((E' ∪ {ω | σ m ω < T}) ∪ {ω | σ' m ω < T} ∪ RA)
      {ω | (m : ℝ) < |Q 0 ω|}
    have hU3 := measureReal_union_le (μ := P) ((E' ∪ {ω | σ m ω < T}) ∪ {ω | σ' m ω < T}) RA
    have hU4 := measureReal_union_le (μ := P) (E' ∪ {ω | σ m ω < T}) {ω | σ' m ω < T}
    have hU5 := measureReal_union_le (μ := P) E' {ω | σ m ω < T}
    rw [hRHS]
    linarith
  have hlim : Tendsto (fun m : ℕ => RHS + (P.real {ω | σ m ω < T} + P.real {ω | σ' m ω < T} +
      P.real {ω | (m : ℝ) < |Q 0 ω|})) atTop (𝓝 (RHS + (0 + 0 + 0))) :=
    tendsto_const_nhds.add (((tendsto_real_localizing hσloc T).add
      (tendsto_real_localizing hσ'loc T)).add
      (tendsto_real_abs_gt ((hQ 0).mono (ℱ.le 0) le_rfl)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto' hlim claim

end EthierKurtz.LMM

open EthierKurtz in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (U V Q I : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable[ℱ t] (U t)) (hV : ∀ t, Measurable[ℱ t] (V t))
    (hQ : ∀ t, Measurable[ℱ t] (Q t)) (hI : ∀ t, Measurable[ℱ t] (I t))
    (hUpath : HasCadlagPaths U) (hVpath : HasCadlagPaths V) (hQpath : HasCadlagPaths Q)
    (hIcont : ∀ ω, Continuous (fun t => I t ω))
    (hM : IsSourceLocalMartingale P ℱ (fun t ω => U t ω - V t ω))
    (hMM : IsSourceLocalMartingale P ℱ (fun t ω => (U t ω - V t ω) ^ 2 - Q t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (hI0 : ∀ ω, I 0 ω = 0)
    (hIinc : ∀ ω (s t : ℝ≥0), s ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      0 ≤ I t ω - I s ω ∧ I t ω - I s ω ≤ c * ((t : ℝ) - s))
    (hJU : expectedStoppedMaxJump P U 2 T τ ≠ ∞) (hJV : expectedStoppedMaxJump P V 2 T τ ≠ ∞)
    (hJQ : expectedStoppedMaxJump P Q 1 T τ ≠ ∞)
    (γ : ℝ) (hγ : 0 < γ) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      5 * ε ≤ |stoppedProcess (fun t ω => U t ω - V t ω) τ s ω -
        stoppedProcess (fun t ω => U t ω - V t ω) τ t ω|} ≤
      P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ γ / 2 ≤ |Q t ω - I t ω|} +
      4 / ε ^ 2 * ((expectedStoppedMaxJump P U 2 T τ).toReal +
        (expectedStoppedMaxJump P V 2 T τ).toReal) +
      (c * (T + 2) + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / (K * ε ^ 2) +
      K * (2 * c * δ + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / ε ^ 2 := by
  exact EthierKurtz.LMM.lmm P ℱ U V Q I hU hV hQ hI hUpath hVpath hQpath hIcont hM hMM τ hτ T c hc hI0 hIinc hJU hJV hJQ γ hγ δ hδ K hK ε hε
