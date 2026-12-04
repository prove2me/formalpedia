-- Prove2me | solution 1 for TemporalVoter.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T11:28:31.199886+00:00
-- url     : https://prove2.me/submissions/86cfda23-8eea-4c3e-9238-0a3c93768ddd

import Theorems.hex_80.hex_e0.Thm_TemporalVoter_theorem_3_1
import Theorems.hex_e2.hex_f9.Thm_TemporalVoter_theorem_1_3_claim
import Definitions.hex_90.hex_b4.Def_TemporalVoter_TwoOpinionBound
import Definitions.hex_ab.hex_a1.Def_TemporalVoter_metaphaseIndex
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory ProbabilityTheory TemporalVoter Preorder Finset
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1800000

private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem history_measurable {V : Type} [Fintype V] {k : ℕ} (u : ℕ) (h : ℕ → V → Fin k) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin k) u] (historyEvent u h) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨{frestrictLe u h}, MeasurableSet.singleton _, ?_⟩
  ext ω
  change frestrictLe u ω = frestrictLe u h ↔ ∀ s ≤ u, ω s = h s
  constructor
  · exact fun he s hs => congrFun he (⟨s, Finset.mem_Iic.mpr hs⟩ : ↥(Finset.Iic u))
  · intro he
    funext i
    exact he i (Finset.mem_Iic.mp i.2)

private theorem initial_path {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ} (σ : V → Fin k) :
    ∀ᵐ ω ∂voterLaw T k σ, ω 0 = σ := by
  let P := voterLaw T k σ
  let u : ↥(Finset.Iic (0 : ℕ)) → V → Fin k := fun _ => σ
  have hmap : P.map (frestrictLe 0) = Measure.dirac u := by
    change (Kernel.traj (X := fun _ => V → Fin k) (stepKernel T k) 0 u).map (frestrictLe 0) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have he : ∀ᵐ ω ∂P, frestrictLe 0 ω = u := by
    apply (ae_map_iff (measurable_frestrictLe 0).aemeasurable (MeasurableSet.singleton _)).1
    rw [hmap, ae_dirac_eq]
    rfl
  exact he.mono fun ω hω => congrFun hω (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic (0 : ℕ)))

private def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i

private theorem prefix_mono (φ : ℕ → ℝ) (hφ : ∀ i, 0 ≤ φ i) : Monotone (prefixSum φ) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => hφ i)

private theorem phaseIndex_prefix_ge (φ : ℕ → ℝ) {r : ℕ} (h : ∃ ℓ, (r : ℝ) ≤ prefixSum φ ℓ) :
    (r : ℝ) ≤ prefixSum φ (phaseIndex φ r) := Nat.sInf_mem h

private theorem phaseIndex_min (φ : ℕ → ℝ) {r ℓ : ℕ} (h : (r : ℝ) ≤ prefixSum φ ℓ) :
    phaseIndex φ r ≤ ℓ := Nat.sInf_le h

private theorem phaseIndex_mono_of_reach (φ : ℕ → ℝ) {r s : ℕ} (hrs : r ≤ s)
    (hs : ∃ ℓ, (s : ℝ) ≤ prefixSum φ ℓ) : phaseIndex φ r ≤ phaseIndex φ s :=
  phaseIndex_min φ ((by exact_mod_cast hrs : (r : ℝ) ≤ s).trans (phaseIndex_prefix_ge φ hs))

private theorem phaseStart_mono_of_reach (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {r s : ℕ} (hrs : r ≤ s)
    (hs : ∃ ℓ, (s : ℝ) ≤ prefixSum φ ℓ) : phaseStart Δ φ r ≤ phaseStart Δ φ s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (phaseIndex_mono_of_reach φ hrs hs))
    (fun _ _ _ => Nat.zero_le _)

private theorem phaseIndex_zero (φ : ℕ → ℝ) : phaseIndex φ 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact phaseIndex_min φ (by simp [prefixSum])

private theorem phaseStart_zero (Δ : ℕ → ℕ) (φ : ℕ → ℝ) : phaseStart Δ φ 0 = 0 := by
  simp [phaseStart, Iminus, phaseIndex_zero]

private theorem metaphase_le_cap {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} (α : ℕ) (ω : ℕ → V → Fin k) :
    metaphaseIndex T B Δ φ α ω ≤ rmax T B := by
  unfold metaphaseIndex
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.find_min' _ (Or.inl rfl)

private theorem metaphase_at_threshold {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} {α r : ℕ} (ω : ℕ → V → Fin k)
    (h : ((opinionsPresent (ω (phaseStart Δ φ r))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1) :
    metaphaseIndex T B Δ φ α ω ≤ r := by
  unfold metaphaseIndex
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.find_min' _ (Or.inr h)

private theorem metaphase_first_threshold {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} {α : ℕ} (ω : ℕ → V → Fin k)
    (hα : α ≠ 0) (hcap : metaphaseIndex T B Δ φ α ω < rmax T B) :
    ((opinionsPresent (ω (phaseStart Δ φ (metaphaseIndex T B Δ φ α ω)))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1 := by
  unfold metaphaseIndex at hcap ⊢
  simp only [if_neg hα] at hcap ⊢
  exact (Nat.find_spec (⟨rmax T B, Or.inl rfl⟩ : ∃ r, r = rmax T B ∨
    ((opinionsPresent (ω (phaseStart Δ φ r))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1)).resolve_left hcap.ne

private theorem consensus_iff_card_le_one {V : Type} [Fintype V] {k : ℕ} (x : V → Fin k) :
    IsConsensus x ↔ (opinionsPresent x).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  constructor
  · intro hx q r hq hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
    exact hx v w
  · intro hx v w
    exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)

private theorem measurable_prefix_event {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (c : ℕ) (E : Set (ℕ → α))
    (hE : ∀ ω η, (∀ i ≤ c, ω i = η i) → (ω ∈ E ↔ η ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => α) c] E := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨(frestrictLe c) '' E, MeasurableSet.of_discrete, ?_⟩
  ext ω
  change (∃ η ∈ E, frestrictLe c η = frestrictLe c ω) ↔ ω ∈ E
  constructor
  · rintro ⟨η, hη, he⟩
    apply (hE η ω ?_).1 hη
    intro i hi
    exact congrFun he (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic c))
  · intro hω
    exact ⟨ω, hω, rfl⟩

private theorem integral_le_of_history {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (P : Measure (ℕ → α)) [IsFiniteMeasure P] (t : ℕ)
    (A : Set (ℕ → α)) (hA : ∀ ω η, (∀ i ≤ t, ω i = η i) → (ω ∈ A ↔ η ∈ A))
    (f g : (ℕ → α) → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hstep : ∀ η ∈ A, 0 < P (historyEvent t η) →
      (∫ ω, f ω ∂P[|historyEvent t η]) ≤ ∫ ω, g ω ∂P[|historyEvent t η]) :
    (∫ ω in A, f ω ∂P) ≤ ∫ ω in A, g ω ∂P := by
  let B (p : ↥(Finset.Iic t) → α) := A ∩ (frestrictLe t) ⁻¹' {p}
  have hB (p) : MeasurableSet (B p) :=
    ((Filtration.piLE (X := fun _ : ℕ => α)).le t A (measurable_prefix_event t A hA)).inter
      ((measurable_frestrictLe _ : Measurable (frestrictLe t : (ℕ → α) → _))
        (MeasurableSet.singleton p))
  have hdisj : Pairwise (fun p q => Disjoint (B p) (B q)) := by
    intro p q hpq
    apply Set.disjoint_left.2
    intro ω hωp hωq
    exact hpq (hωp.2.symm.trans hωq.2)
  have hcover : (⋃ p, B p) = A := by
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hw⟩ => hw.1, fun hw => ⟨frestrictLe t ω, hw, rfl⟩⟩
  rw [← hcover, integral_iUnion_fintype hB hdisj (fun _ => hf.integrableOn),
    integral_iUnion_fintype hB hdisj (fun _ => hg.integrableOn)]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : (B p).Nonempty
  · obtain ⟨η, hη⟩ := hp
    have hb : B p = historyEvent t η := by
      ext ω
      have he (hω : frestrictLe t ω = frestrictLe t η) : ∀ i ≤ t, ω i = η i :=
        fun i hi => congrFun hω (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic t))
      constructor
      · intro hω
        exact he (hω.2.trans hη.2.symm)
      · intro hω
        refine ⟨(hA ω η hω).2 hη.1, ?_⟩
        refine (show frestrictLe t ω = frestrictLe t η from ?_).trans hη.2
        funext i
        exact hω i (Finset.mem_Iic.mp i.2)
    rw [hb]
    by_cases hpos : 0 < P (historyEvent t η)
    · have hcond := hstep η hη.1 hpos
      simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
      exact le_of_mul_le_mul_left hcond
        (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
          (ENNReal.inv_ne_top.mpr hpos.ne'))
    · rw [Measure.restrict_eq_zero.mpr (le_antisymm (not_lt.mp hpos) bot_le), integral_zero_measure,
        integral_zero_measure]
  · simp [Set.not_nonempty_iff_eq_empty.mp hp]

private def stageAllowance (b m d κ : ℝ) (α : ℕ) : ℕ :=
  1 + ⌈b * (6 * m / d * (1 / ((5 / 6 : ℝ) ^ (α + 1) * κ)) + Real.log (1 + 12 * m))⌉₊

private theorem terminal_scale_exists (κ : ℝ) (hκ : 0 < κ) : ∃ β : ℕ, (5 / 6 : ℝ) ^ β * κ ≤ 1 := by
  obtain ⟨β, hβ⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hκ) (by norm_num : (5 / 6 : ℝ) < 1)
  exact ⟨β, ((lt_div_iff₀ hκ).mp hβ).le⟩

private theorem allowance_budget (b m d κ n : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hd : 0 < d)
    (hκ : 1 < κ) (hkn : κ ≤ n) (hmn : m ≤ n ^ 2) (hnm : n / 2 ≤ m / d)
    (β : ℕ) (hmin : ∀ j < β, 1 < (5 / 6 : ℝ) ^ j * κ) :
    ∑ j ∈ Finset.range β, (stageAllowance b m d κ j : ℝ) ≤ 1000 * (b + 1) * (m / d) := by
  let q : ℝ := 5 / 6
  have hq : 0 < q := by norm_num [q]
  have hκp : 0 < κ := by linarith
  have hn : 1 ≤ n := by linarith
  have hnp : 0 < n := by linarith
  let A (j : ℕ) : ℝ := 1 / (q ^ j * κ)
  have hA (j) : 0 < A j := by dsimp [A]; positivity
  have hAstep (j) : A (j + 1) = (6 / 5 : ℝ) * A j := by
    dsimp only [A]
    rw [pow_succ]
    field_simp [hq.ne', hκp.ne']
    norm_num [q]
  have hAmax : A β ≤ 2 := by
    cases β with
    | zero =>
      change 1 / (q ^ 0 * κ) ≤ 2
      rw [pow_zero, one_mul]
      apply (div_le_iff₀ hκp).2
      linarith
    | succ k =>
      rw [hAstep]
      have hk : A k ≤ 1 := (div_le_iff₀ (by dsimp [q]; positivity)).2 (by simpa [q] using (hmin k k.lt_succ_self).le)
      linarith
  have hGeom (j : ℕ) : (∑ i ∈ Finset.range j, A (i + 1)) = 6 * (A j - A 0) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, hAstep]; ring
  have hA_sum : (∑ j ∈ Finset.range β, A (j + 1)) ≤ 12 := by rw [hGeom]; linarith [hA 0]
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hβ : (β : ℝ) ≤ 6 * Real.log n + 1 := by
    cases β with
    | zero => simp; linarith
    | succ k =>
      have hk : (1 : ℝ) < q ^ k * κ := hmin k k.lt_succ_self
      have hl := Real.log_lt_log one_pos hk
      rw [Real.log_one, Real.log_mul (pow_ne_zero _ hq.ne') hκp.ne', Real.log_pow] at hl
      have hlogq : Real.log q ≤ -(1 / 6 : ℝ) := by
        have he := Real.log_le_sub_one_of_pos hq
        norm_num [q] at he ⊢
        exact he
      have hmul := mul_le_mul_of_nonneg_left hlogq (show 0 ≤ (k : ℝ) by positivity)
      have hlogk := Real.log_le_log hκp hkn
      push_cast
      linarith
  have hlogm : Real.log (1 + 12 * m) ≤ 12 + 2 * Real.log n := by
    have hs : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ hn
    have hbound : 1 + 12 * m ≤ 13 * n ^ 2 := by linarith
    have he := Real.log_le_log (show 0 < 1 + 12 * m by linarith) hbound
    rw [Real.log_mul (by norm_num : (13 : ℝ) ≠ 0) (pow_ne_zero _ hnp.ne'), Real.log_pow] at he
    have h13 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13)
    norm_num at he h13
    linarith
  have hsmall : Real.log n ≤ 2 * Real.sqrt n := by
    have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnp)
    rw [Real.log_sqrt hnp.le] at he
    linarith
  have hsq : Real.log n ^ 2 ≤ 4 * n := by
    have hs := pow_le_pow_left₀ hlogn hsmall 2
    rw [mul_pow, Real.sq_sqrt hnp.le] at hs
    nlinarith only [hs]
  have hlinn : Real.log n ≤ 2 * n := by
    have hroot : Real.sqrt n ≤ n := by
      calc
        Real.sqrt n ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [mul_nonneg hnp.le (sub_nonneg.mpr hn)])
        _ = n := Real.sqrt_sq hnp.le
    linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + 12 * m) := Real.log_nonneg (by linarith)
  let C := 2 + b * Real.log (1 + 12 * m)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkstep (j : ℕ) : (stageAllowance b m d κ j : ℝ) ≤ C + b * (6 * m / d) * A (j + 1) := by
    have hnonneg : 0 ≤ b * (6 * m / d * A (j + 1) + Real.log (1 + 12 * m)) := by positivity
    have hceil := (Nat.ceil_lt_add_one hnonneg).le
    change (↑(1 + ⌈b * (6 * m / d * A (j + 1) + Real.log (1 + 12 * m))⌉₊) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    dsimp [C]
    linarith
  have hsum : ∑ j ∈ Finset.range β, (stageAllowance b m d κ j : ℝ) ≤
      (β : ℝ) * C + b * (6 * m / d) * ∑ j ∈ Finset.range β, A (j + 1) := by
    refine (Finset.sum_le_sum fun j _ => hkstep j).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  have hCC : C ≤ 2 + b * (12 + 2 * Real.log n) := by
    dsimp [C]
    linarith [mul_le_mul_of_nonneg_left hlogm hb.le]
  have hlin : 12 * Real.log n + 2 ≤ 26 * n := by linarith
  have hquad : 74 * Real.log n + 12 * Real.log n ^ 2 + 12 ≤ 208 * n := by linarith
  have hpart : (β : ℝ) * C ≤ (26 + 208 * b) * n := by
    calc
      _ ≤ (6 * Real.log n + 1) * C := mul_le_mul_of_nonneg_right hβ hC
      _ ≤ (6 * Real.log n + 1) * (2 + b * (12 + 2 * Real.log n)) :=
        mul_le_mul_of_nonneg_left hCC (by positivity)
      _ = (12 * Real.log n + 2) + b * (74 * Real.log n + 12 * Real.log n ^ 2 + 12) := by ring
      _ ≤ (26 + 208 * b) * n := by
        linarith only [hlin, mul_le_mul_of_nonneg_left hquad hb.le]
  have hmcoef : 0 ≤ b * (6 * m / d) := by positivity
  have hgeom_le := mul_le_mul_of_nonneg_left hA_sum hmcoef
  have hproj := mul_le_mul_of_nonneg_left (show n ≤ 2 * (m / d) by linarith) (show 0 ≤ 26 + 208 * b by positivity)
  have hmpos : 0 ≤ m / d := div_nonneg hm hd.le
  have hhpos := mul_nonneg hb.le hmpos
  have hscale : 6 * m / d = 6 * (m / d) := by ring
  rw [hscale] at hsum hgeom_le
  nlinarith only [hsum, hpart, hgeom_le, hproj, hmpos, hhpos]

private theorem natural_window_count (M a b : ℕ) (hb : b ≤ M) :
    (∑ r ∈ Finset.range M, (if a ≤ r ∧ r < b then 1 else 0 : ℝ)) = ((b - a : ℕ) : ℝ) := by
  have he : (Finset.range M).filter (fun r => a ≤ r ∧ r < b) = Finset.Ico a b := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, he]
  simp [Nat.card_Ico]

private theorem expected_metaphase_length {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M L : ℕ) (start stop : Ω → ℕ) (hstart : Measurable start)
    (hstop : Measurable stop) (hcap : ∀ ω, stop ω ≤ M)
    (hprob : ∀ r < M, (P {ω | start ω ≤ r ∧ r + L < stop ω}).toReal ≤
      (2 / 3 : ℝ) * (P {ω | start ω ≤ r ∧ r < stop ω}).toReal) :
    ∫ ω, ((stop ω - start ω : ℕ) : ℝ) ∂P ≤ 3 * (L : ℝ) := by
  let A (r : ℕ) := {ω | start ω ≤ r ∧ r < stop ω}
  let C (r : ℕ) := {ω | start ω ≤ r ∧ r + L < stop ω}
  let I (r : ℕ) (ω : Ω) : ℝ := (A r).indicator 1 ω
  let J (r : ℕ) (ω : Ω) : ℝ := (C r).indicator 1 ω
  let U (ω : Ω) := ∑ r ∈ Finset.range M, I r ω
  let W (ω : Ω) := ∑ r ∈ Finset.range M, J r ω
  have hmA (r) : MeasurableSet (A r) := (measurableSet_le hstart measurable_const).inter
    (measurableSet_lt measurable_const hstop)
  have hmC (r) : MeasurableSet (C r) := (measurableSet_le hstart measurable_const).inter
    (measurableSet_lt measurable_const hstop)
  have hI (r) : Integrable (I r) P := (integrable_const 1).indicator (hmA r)
  have hJ (r) : Integrable (J r) P := (integrable_const 1).indicator (hmC r)
  have hU (ω) : U ω = ((stop ω - start ω : ℕ) : ℝ) := by
    have he (r : ℕ) : I r ω = if start ω ≤ r ∧ r < stop ω then 1 else 0 := by
      simp only [I, A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    simp only [U, he]
    exact natural_window_count M _ _ (hcap ω)
  have hW (ω) : W ω = (((stop ω - L) - start ω : ℕ) : ℝ) := by
    have he (r : ℕ) : J r ω = if start ω ≤ r ∧ r < stop ω - L then 1 else 0 := by
      have hequiv : (r + L < stop ω) ↔ (r < stop ω - L) := by omega
      simp only [J, C, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hequiv]
    simp only [W, he]
    exact natural_window_count M _ _ ((Nat.sub_le _ _).trans (hcap ω))
  have hpoint (ω) : U ω ≤ W ω + L := by
    rw [hU, hW]
    exact_mod_cast (show stop ω - start ω ≤ stop ω - L - start ω + L by omega)
  have hUI : Integrable U P := integrable_finsetSum _ fun r _ => hI r
  have hWI : Integrable W P := integrable_finsetSum _ fun r _ => hJ r
  have hmean := integral_mono hUI (hWI.add (integrable_const (L : ℝ))) hpoint
  change (∫ ω, U ω ∂P) ≤ (∫ ω, W ω + (L : ℝ) ∂P) at hmean
  rw [integral_add hWI (integrable_const (L : ℝ)), integral_const, probReal_univ, one_smul] at hmean
  have hmeanW : (∫ ω, W ω ∂P) ≤ (2 / 3 : ℝ) * ∫ ω, U ω ∂P := by
    unfold W U
    rw [integral_finsetSum _ (fun r _ => hJ r), integral_finsetSum _ (fun r _ => hI r), Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    change (∫ ω, (C r).indicator 1 ω ∂P) ≤ (2 / 3 : ℝ) * ∫ ω, (A r).indicator 1 ω ∂P
    rw [integral_indicator_one (hmC r), integral_indicator_one (hmA r), measureReal_def, measureReal_def]
    exact hprob r (Finset.mem_range.mp hr)
  rw [← integral_congr_ae (ae_of_all _ hU)]
  linarith

private theorem scale_antitone (κ : ℝ) (hκ : 0 ≤ κ) :
    Antitone (fun α : ℕ => (5 / 6 : ℝ) ^ α * κ) :=
  fun _ _ hab => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) hκ

private theorem metaphase_mono {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} (ω : ℕ → V → Fin k) :
    Monotone (fun α => metaphaseIndex T B Δ φ α ω) := by
  intro α β hle
  change metaphaseIndex T B Δ φ α ω ≤ metaphaseIndex T B Δ φ β ω
  by_cases hα : α = 0
  · simp [hα, metaphaseIndex]
  by_cases hcap : metaphaseIndex T B Δ φ β ω = rmax T B
  · rw [hcap]
    exact metaphase_le_cap T B Δ φ α ω
  · have hβ : β ≠ 0 := by omega
    have hbelow := lt_of_le_of_ne (metaphase_le_cap T B Δ φ β ω) hcap
    exact metaphase_at_threshold T B Δ φ ω
      ((metaphase_first_threshold T B Δ φ ω hβ hbelow).trans
        (max_le_max (scale_antitone _ (by positivity) hle) le_rfl))

private theorem metaphase_prefix {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} (α r : ℕ)
    (hr : ∃ ℓ, (r : ℝ) ≤ prefixSum φ ℓ)
    (ω η : ℕ → V → Fin k) (hagree : ∀ i ≤ phaseStart Δ φ r, ω i = η i) :
    (metaphaseIndex T B Δ φ α ω ≤ r ↔ metaphaseIndex T B Δ φ α η ≤ r) := by
  by_cases hα : α = 0
  · simp [hα, metaphaseIndex]
  by_cases hcap : rmax T B ≤ r
  · exact iff_of_true ((metaphase_le_cap T B Δ φ α ω).trans hcap)
      ((metaphase_le_cap T B Δ φ α η).trans hcap)
  have hforward (x y : ℕ → V → Fin k) (hxy : ∀ i ≤ phaseStart Δ φ r, x i = y i)
      (hx : metaphaseIndex T B Δ φ α x ≤ r) : metaphaseIndex T B Δ φ α y ≤ r := by
    have hlt : metaphaseIndex T B Δ φ α x < rmax T B := hx.trans_lt (lt_of_not_ge hcap)
    have hthreshold := metaphase_first_threshold T B Δ φ x hα hlt
    rw [hxy _ (phaseStart_mono_of_reach Δ φ hx hr), hxy 0 (Nat.zero_le _)] at hthreshold
    exact (metaphase_at_threshold T B Δ φ y hthreshold).trans hx
  exact ⟨hforward ω η hagree, hforward η ω fun i hi => (hagree i hi).symm⟩

private theorem measurable_metaphase {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} (α : ℕ)
    (hreach : ∃ ℓ, (rmax T B : ℝ) ≤ prefixSum φ ℓ) :
    Measurable (fun ω : ℕ → V → Fin k => metaphaseIndex T B Δ φ α ω) := by
  let R (ω : ℕ → V → Fin k) := metaphaseIndex T B Δ φ α ω
  have hle (r : ℕ) : MeasurableSet {ω | R ω ≤ r} := by
    by_cases hcap : rmax T B ≤ r
    · convert MeasurableSet.univ using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (metaphase_le_cap T B Δ φ α ω).trans hcap
    · have hle : r ≤ rmax T B := by omega
      obtain ⟨ℓ, hℓ⟩ := hreach
      have hr : ∃ ℓ, (r : ℝ) ≤ prefixSum φ ℓ :=
        ⟨ℓ, (by exact_mod_cast hle : (r : ℝ) ≤ rmax T B).trans hℓ⟩
      exact (Filtration.piLE (X := fun _ : ℕ => V → Fin k)).le _
        _ (measurable_prefix_event _ _ (metaphase_prefix T B Δ φ α r hr))
  apply measurable_to_countable'
  intro i
  cases i with
  | zero =>
      convert hle 0 using 1
      ext ω
      simp [R]
  | succ i =>
      convert (hle (i + 1)).diff (hle i) using 1
      ext ω
      change R ω = i + 1 ↔ R ω ≤ i + 1 ∧ ¬R ω ≤ i
      omega

private theorem graph_size_bounds {V : Type} [Fintype V] [Nonempty V] (T : TemporalGraph V) :
    0 < T.dmin ∧ 0 ≤ T.m ∧ T.m ≤ (Fintype.card V : ℝ) ^ 2 ∧
      (Fintype.card V : ℝ) / 2 ≤ T.m / T.dmin := by
  have hd : 0 < T.dmin := lt_of_lt_of_le zero_lt_one
    (le_ciInf fun v => by exact_mod_cast T.one_le_d v)
  have hm : 0 ≤ T.m := by unfold TemporalGraph.m; positivity
  have hbdd : BddBelow (Set.range fun v => (T.d v : ℝ)) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; positivity⟩
  have hsum : (Fintype.card V : ℝ) * T.dmin ≤ ∑ v, (T.d v : ℝ) := by
    calc
      _ = ∑ _v : V, T.dmin := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => ciInf_le hbdd v
  have hdeg (v : V) : (T.d v : ℝ) ≤ Fintype.card V := by
    have he := (T.G 0).degree_lt_card_verts v
    rw [T.degree_eq] at he
    exact_mod_cast he.le
  have hbound : (∑ v, (T.d v : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _v : V, (Fintype.card V : ℝ) := Finset.sum_le_sum fun v _ => hdeg v
      _ = _ := by simp [pow_two]
  refine ⟨hd, hm, ?_, ?_⟩
  · unfold TemporalGraph.m
    linarith [sq_nonneg (Fintype.card V : ℝ)]
  · apply (le_div_iff₀ hd).2
    unfold TemporalGraph.m
    linarith

private theorem terminal_scale_positive {κ : ℝ} (hκ : 1 < κ) {β : ℕ}
    (hβ : (5 / 6 : ℝ) ^ β * κ ≤ 1) : 0 < β := by
  by_contra! h
  have hz : β = 0 := by omega
  simp [hz] at hβ
  linarith

private theorem lower_scale_bound (κ : ℝ) (β : ℕ) (hβ : 0 < β)
    (hmin : ∀ j < β, 1 < (5 / 6 : ℝ) ^ j * κ) {i : ℕ} (hi : i ≤ β)
    (hκ : 0 ≤ κ) : (1 / 2 : ℝ) ≤ (5 / 6 : ℝ) ^ i * κ := by
  refine le_trans ?_ (scale_antitone κ hκ hi)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hβ.ne'
  change (1 / 2 : ℝ) ≤ (5 / 6 : ℝ) ^ (w + 1) * κ
  rw [pow_succ]
  linarith [hmin w (Nat.lt_succ_self w)]

private theorem expected_stage_bound (b : ℝ) (hb : 0 < b) (hTwo : TwoOpinionBound b)
    (B : ℝ) (hB : 0 < B) {V : Type} [Fintype V] (T : TemporalGraph V) (hd : 0 < T.dmin)
    (hm : 0 ≤ T.m) (k : ℕ) (σ₀ : V → Fin k) (Δ : ℕ → ℕ) (φ : ℕ → ℝ)
    (hΔ : ∀ j, 1 ≤ Δ j) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1)
    (hcond : ∀ j, φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j))
    (hreach : ∃ ℓ, (rmax T B : ℝ) ≤ prefixSum φ ℓ)
    (α : ℕ) (hscale : (1 / 2 : ℝ) ≤ (5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent σ₀).card) :
    ∫ ω, ((metaphaseIndex T B Δ φ (α + 1) ω - metaphaseIndex T B Δ φ α ω : ℕ) : ℝ)
        ∂voterLaw T k σ₀ ≤ 3 * (stageAllowance b T.m T.dmin (opinionsPresent σ₀).card α : ℝ) := by
  let P := voterLaw T k σ₀
  have : IsProbabilityMeasure P := voterLaw_probability T k σ₀
  let M := rmax T B
  let L := stageAllowance b T.m T.dmin (opinionsPresent σ₀).card α
  let R (i : ℕ) (ω : ℕ → V → Fin k) := metaphaseIndex T B Δ φ i ω
  have hR (i : ℕ) : Measurable (R i) := measurable_metaphase T B Δ φ i hreach
  apply expected_metaphase_length P M L (R α) (R (α + 1)) (hR α) (hR (α + 1))
    (metaphase_le_cap T B Δ φ (α + 1))
  intro r hr
  let u := phaseStart Δ φ r
  let A := {ω | R α ω ≤ r ∧ r < R (α + 1) ω}
  let C := {ω | r + L < R (α + 1) ω}
  have hmC : MeasurableSet C := measurableSet_lt measurable_const (hR (α + 1))
  have hrreach : ∃ ℓ, (r : ℝ) ≤ prefixSum φ ℓ := by
    obtain ⟨ℓ, hℓ⟩ := hreach
    exact ⟨ℓ, (by exact_mod_cast hr.le : (r : ℝ) ≤ M).trans hℓ⟩
  have hprefix (ω η : ℕ → V → Fin k) (hagree : ∀ i ≤ u, ω i = η i) : ω ∈ A ↔ η ∈ A := by
    change (R α ω ≤ r ∧ r < R (α + 1) ω) ↔ (R α η ≤ r ∧ r < R (α + 1) η)
    simp only [← not_le]
    exact and_congr (metaphase_prefix T B Δ φ α r hrreach ω η hagree)
      (not_congr (metaphase_prefix T B Δ φ (α + 1) r hrreach ω η hagree))
  have hmean := integral_le_of_history P u A hprefix
    (C.indicator (1 : (ℕ → V → Fin k) → ℝ)) (fun _ => (2 / 3 : ℝ))
    ((integrable_const 1).indicator hmC) (integrable_const _) (by
      intro h hh hpos
      let E := historyEvent u h
      let ν := P[|E]
      have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos.ne'
      have hinit : h 0 = σ₀ := by
        obtain ⟨ω, hwE, hw₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
          (ae_restrict_of_ae (initial_path T σ₀))
        exact (hwE 0 (Nat.zero_le u)).symm.trans hw₀
      let N : ℝ := (opinionsPresent (h (phaseStart Δ φ (R α h)))).card
      let S : ℝ := (5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent σ₀).card
      have hh' : R α h ≤ r ∧ r < R (α + 1) h := hh
      have hN : S < N := by
        by_contra! hle
        have hle' : N ≤ max ((5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent (h 0)).card) 1 := by
          rw [hinit]
          exact hle.trans (le_max_left _ _)
        exact (not_le_of_gt hh'.2) ((metaphase_at_threshold T B Δ φ h hle').trans hh'.1)
      have hSp : 0 < S := lt_of_lt_of_le (by norm_num) hscale
      have hNp : 0 < N := hSp.trans hN
      have hratio : 6 * T.m / (T.dmin * N) ≤ 6 * T.m / T.dmin * (1 / S) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (6 * T.m / T.dmin) N]
        simpa [one_div] using mul_le_mul_of_nonneg_left (inv_anti₀ hSp hN.le)
          (by positivity : 0 ≤ 6 * T.m / T.dmin)
      have hlog : Real.log (1 + 6 * T.m / N) ≤ Real.log (1 + 12 * T.m) := by
        apply Real.log_le_log (by positivity)
        suffices 6 * T.m / N ≤ 12 * T.m by linarith
        apply (div_le_iff₀ hNp).2
        nlinarith only [mul_nonneg hm (show 0 ≤ N - 1 / 2 by linarith [hN, hscale])]
      let L' := 1 + ⌈b * (6 * T.m / (T.dmin * N) + Real.log (1 + 6 * T.m / N))⌉₊
      have hLL : L' ≤ L := by
        apply Nat.add_le_add_left
        apply Nat.ceil_le_ceil
        exact mul_le_mul_of_nonneg_left (add_le_add hratio hlog) hb.le
      have hdet (ω : ℕ → V → Fin k) (hω : ω ∈ E) : R α ω ≤ r ∧ r < R (α + 1) ω :=
        (hprefix ω h hω).2 hh
      have hclaim : ν {ω | r + L' < R (α + 1) ω} ≤ (2 / 3 : ℝ≥0∞) :=
        theorem_1_3_claim b hb hTwo B hB T k σ₀ Δ φ hΔ hφ hcond hreach r α h hpos hdet
      have hC : ν C ≤ (2 / 3 : ℝ≥0∞) :=
        (measure_mono fun _ hw => (Nat.add_le_add_left hLL r).trans_lt hw).trans hclaim
      have hfin : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
      rw [integral_indicator_one hmC, integral_const, probReal_univ, one_smul, measureReal_def]
      have hreal := (ENNReal.toReal_le_toReal (measure_ne_top ν C) hfin).2 hC
      simpa [ENNReal.toReal_div] using hreal)
  rw [integral_indicator_one hmC, measureReal_restrict_apply hmC,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm (P.real A)] at hmean
  have hCA : C ∩ A = {ω | R α ω ≤ r ∧ r + L < R (α + 1) ω} := by
    ext ω
    change (r + L < R (α + 1) ω ∧ (R α ω ≤ r ∧ r < R (α + 1) ω)) ↔
      (R α ω ≤ r ∧ r + L < R (α + 1) ω)
    omega
  rw [hCA] at hmean
  exact hmean

theorem solution : ∃ b : ℝ, 0 < b ∧
    ∀ (V : Type) [Fintype V] (T : TemporalGraph V) (k : ℕ) (σ₀ : V → Fin k)
      (Δ : ℕ → ℕ) (φ : ℕ → ℝ), (∀ j, 1 ≤ Δ j) → (∀ j, 0 ≤ φ j ∧ φ j ≤ 1) →
      (∀ j, φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j)) →
      ∀ hJ : ∃ j, b * T.m / T.dmin ≤ ∑ ℓ ∈ Finset.range (j + 1), φ ℓ,
      (1 / 2 : ℝ≥0∞) ≤ voterLaw T k σ₀
        {ω | ∃ t, t ≤ ∑ ℓ ∈ Finset.range (Nat.find hJ + 1), Δ ℓ ∧ IsConsensus (ω t)} := by
  obtain ⟨b, hb, hTwo⟩ := theorem_3_1
  let B : ℝ := 100000 * (b + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro V _ T k σ₀ Δ φ hΔ hφ hcond hJ
  let P := voterLaw T k σ₀
  have : IsProbabilityMeasure P := voterLaw_probability T k σ₀
  let J := Nat.find hJ
  let D := ∑ ℓ ∈ Finset.range (J + 1), Δ ℓ
  let Success := {ω : ℕ → V → Fin k | ∃ t, t ≤ D ∧ IsConsensus (ω t)}
  change (1 / 2 : ℝ≥0∞) ≤ P Success
  by_cases hσ : IsConsensus σ₀
  · have hSuccess : ∀ᵐ ω ∂P, ω ∈ Success := (initial_path T σ₀).mono fun ω hω =>
      ⟨0, Nat.zero_le _, hω ▸ hσ⟩
    have hone : (1 : ℝ≥0∞) ≤ P Success := by
      rw [← measure_univ (μ := P)]
      exact measure_mono_ae (hSuccess.mono fun _ hw _ => hw)
    exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans hone
  have : Nonempty V := by
    by_contra! h
    have : IsEmpty V := h
    exact hσ (fun v _ => isEmptyElim v)
  let κ : ℝ := (opinionsPresent σ₀).card
  let n : ℝ := Fintype.card V
  have hκ : 1 < κ := by
    have hc : 1 < (opinionsPresent σ₀).card :=
      lt_of_not_ge <| fun h => hσ ((consensus_iff_card_le_one σ₀).2 h)
    change (1 : ℝ) < ((opinionsPresent σ₀).card : ℝ)
    exact_mod_cast hc
  have hκn : κ ≤ n := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset V)) (f := σ₀)
    rw [Finset.card_univ] at h
    change ((opinionsPresent σ₀).card : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast h
  obtain ⟨hd, hm, hmn, hnm⟩ := graph_size_bounds T
  have hκ0 : 0 ≤ κ := by positivity
  let β := Nat.find (terminal_scale_exists κ (zero_lt_one.trans hκ))
  have hβ : (5 / 6 : ℝ) ^ β * κ ≤ 1 :=
    Nat.find_spec (terminal_scale_exists κ (zero_lt_one.trans hκ))
  have hβp : 0 < β := terminal_scale_positive hκ hβ
  have hmin (i : ℕ) (hi : i < β) : 1 < (5 / 6 : ℝ) ^ i * κ :=
    lt_of_not_ge (Nat.find_min (terminal_scale_exists κ (zero_lt_one.trans hκ)) hi)
  let M := rmax T B
  have hreach : ∃ ℓ, (M : ℝ) ≤ prefixSum φ ℓ :=
    ⟨J + 1, (Nat.floor_le (by positivity : 0 ≤ B * T.m / T.dmin)).trans (Nat.find_spec hJ)⟩
  have hdeadline (i : ℕ) (hi : i ≤ M) : phaseStart Δ φ i ≤ D := by
    have hJ' : (M : ℝ) ≤ prefixSum φ (J + 1) :=
      (Nat.floor_le (by positivity : 0 ≤ B * T.m / T.dmin)).trans (Nat.find_spec hJ)
    have hidx := phaseIndex_min φ ((by exact_mod_cast hi : (i : ℝ) ≤ M).trans hJ')
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hidx) (fun _ _ _ => Nat.zero_le _)
  have hq : (1 / 2 : ℝ) ≤ T.m / T.dmin := by linarith only [hnm, hκ, hκn]
  have hBq : (2 : ℝ) ≤ B * (T.m / T.dmin) := by
    dsimp [B]
    nlinarith only [hb, hq, mul_nonneg hb.le (show 0 ≤ T.m / T.dmin - 1 / 2 by linarith)]
  have hM : B * (T.m / T.dmin) / 2 ≤ (M : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (B * T.m / T.dmin)
    change B * T.m / T.dmin < (M : ℝ) + 1 at hfloor
    rw [mul_div_assoc] at hfloor
    linarith
  have hMp : 0 < (M : ℝ) := by linarith only [hM, hBq]
  let R (i : ℕ) (ω : ℕ → V → Fin k) := metaphaseIndex T B Δ φ i ω
  let L (i : ℕ) := stageAllowance b T.m T.dmin κ i
  have hR (i : ℕ) : Measurable (R i) := measurable_metaphase T B Δ φ i hreach
  have hR0 (ω) : R 0 ω = 0 := by simp [R, metaphaseIndex]
  have hcap (i : ℕ) (ω) : R i ω ≤ M := metaphase_le_cap T B Δ φ i ω
  have hmono (ω) : Monotone (fun i => R i ω) := metaphase_mono T B Δ φ ω
  let len (i : ℕ) (ω : ℕ → V → Fin k) : ℝ := ((R (i + 1) ω - R i ω : ℕ) : ℝ)
  let Y (ω : ℕ → V → Fin k) : ℝ := R β ω
  have hcast : Measurable (fun x : ℕ => (x : ℝ)) := measurable_of_countable _
  have hlen (i : ℕ) : Integrable (len i) P := by
    refine (integrable_const (M : ℝ)).mono' (hcast.comp ((hR (i + 1)).sub (hR i))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [len]; positivity)]
    change ((R (i + 1) ω - R i ω : ℕ) : ℝ) ≤ (M : ℝ)
    exact_mod_cast (Nat.sub_le _ _).trans (hcap (i + 1) ω)
  have hY : Integrable Y P := by
    refine (integrable_const (M : ℝ)).mono' (hcast.comp (hR β)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [Y]; positivity)]
    change (R β ω : ℝ) ≤ (M : ℝ)
    exact_mod_cast hcap β ω
  have htotal (ω : ℕ → V → Fin k) (i : ℕ) : (∑ j ∈ Finset.range i, len j ω) = (R i ω : ℝ) := by
    induction i with
    | zero => simp [hR0]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      change (R i ω : ℝ) + ((R (i + 1) ω - R i ω : ℕ) : ℝ) = (R (i + 1) ω : ℝ)
      rw [Nat.cast_sub (hmono ω (Nat.le_succ i))]
      ring
  have hstage (i : ℕ) (hi : i < β) : (∫ ω, len i ω ∂P) ≤ 3 * (L i : ℝ) :=
    expected_stage_bound b hb hTwo B hB T hd hm k σ₀ Δ φ hΔ hφ hcond hreach i
      (lower_scale_bound κ β hβp hmin (Nat.succ_le_of_lt hi) hκ0)
  have hbudget : (∫ ω, Y ω ∂P) ≤ 3000 * (b + 1) * (T.m / T.dmin) := by
    calc
      _ = ∑ i ∈ Finset.range β, ∫ ω, len i ω ∂P := by
        rw [← integral_finsetSum _ (fun i _ => hlen i)]
        exact integral_congr_ae (ae_of_all _ fun ω => (htotal ω β).symm)
      _ ≤ ∑ i ∈ Finset.range β, 3 * (L i : ℝ) :=
        Finset.sum_le_sum fun i hi => hstage i (Finset.mem_range.mp hi)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h := allowance_budget b T.m T.dmin κ n hb hm hd hκ hκn hmn hnm β hmin
        change ∑ i ∈ Finset.range β, (L i : ℝ) ≤ _ at h
        linarith only [h]
  let C := {ω : ℕ → V → Fin k | R β ω = M}
  have hmC : MeasurableSet C := (hR β) (MeasurableSet.singleton M)
  have hmarkov : (M : ℝ) * (P C).toReal ≤ ∫ ω, Y ω ∂P := by
    have hI : Integrable (fun ω => (M : ℝ) * C.indicator 1 ω) P :=
      ((integrable_const (1 : ℝ)).indicator hmC).const_mul M
    have hi := integral_mono hI hY fun ω => by
      by_cases hω : ω ∈ C
      · change R β ω = M at hω
        have hω' : ω ∈ C := hω
        rw [Set.indicator_of_mem hω', Pi.one_apply, mul_one]
        simp [Y, hω]
      · rw [Set.indicator_of_notMem hω, mul_zero]
        dsimp [Y]
        positivity
    rw [integral_const_mul, integral_indicator_one hmC, measureReal_def] at hi
    exact hi
  have hC_real : (P C).toReal ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hMp
    have hnonneg : 0 ≤ (b + 1) * (T.m / T.dmin) := by positivity
    dsimp [B] at hM
    nlinarith only [hmarkov, hbudget, hM, hnonneg]
  have hfin : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hC : P C ≤ (1 / 2 : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P C) hfin).1
    simpa [ENNReal.toReal_div] using hC_real
  have hsuccess : P Cᶜ ≤ P Success := by
    refine measure_mono_ae ((initial_path T σ₀).mono fun ω hω hmem => ?_)
    have hbelow : R β ω < M := lt_of_le_of_ne (hcap β ω) hmem
    have hthreshold := metaphase_first_threshold T B Δ φ ω hβp.ne' hbelow
    rw [hω, max_eq_right hβ] at hthreshold
    exact ⟨phaseStart Δ φ (R β ω), hdeadline _ hbelow.le,
      (consensus_iff_card_le_one _).2 (by exact_mod_cast hthreshold)⟩
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ P Cᶜ := by
    rw [measure_compl hmC (measure_ne_top P C), measure_univ]
    calc
      (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - P C := tsub_le_tsub_left hC _
  exact hhalf.trans hsuccess
