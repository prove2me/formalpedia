-- Prove2me | solution 1 for IncoherentPurity.Adaptive.np_factory_comp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:29:51.831054+00:00
-- url     : https://prove2.me/submissions/ac4b7458-37da-4d7b-9749-bb7aaf361b7a

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

instance aux_cp_coinFinite (p : ℝ) : IsFiniteMeasure (coinLaw p) := ⟨by simp [coinLaw]⟩

instance aux_cp_msc : MeasurableSingletonClass (Unit ⊕ Bool) :=
  ⟨fun x => by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

theorem aux_cp_measurableSet_stopsAt (F : CoinFactory) (n : ℕ) (b : Bool) :
    MeasurableSet {h : F.Seed × (Fin n → Bool) | stopsAt F n b h} := by
  unfold stopsAt
  refine MeasurableSet.inter ?_ ?_
  · exact F.measurable_decision n (measurableSet_singleton _)
  · have : MeasurableSet (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) := by
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      have hm : Measurable fun h : F.Seed × (Fin n → Bool) =>
          (h.1, fun i : Fin j => h.2 ⟨i, lt_trans i.isLt hj⟩) :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply _).comp measurable_snd)
      exact (F.measurable_decision j).comp hm (measurableSet_singleton _)
    have e : (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) =
        {h | ∀ j (hj : j < n), F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩)
          = Sum.inl ()} := by
      ext h; simp [Set.mem_iInter]
    rw [e] at this
    exact this

/-- discrete Fubini over the coin string -/
theorem aux_cp_DF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (p : ℝ) (n : ℕ)
    (A : Set (Ω × (Fin n → Bool))) (hA : MeasurableSet A) :
    (μ.prod (Measure.pi fun _ : Fin n => coinLaw p)) A =
      ∑ x : Fin n → Bool, (∏ j, coinLaw p {x j}) * μ {s | (s, x) ∈ A} := by
  rw [Measure.prod_apply_symm hA, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton, mul_comm]
  rfl

theorem aux_cp_stopMass_DF (F : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass F p n b = ∑ x : Fin n → Bool, (∏ j, coinLaw p {x j}) *
      F.seedLaw {s | stopsAt F n b (s, x)} := by
  have := F.seed_probability
  unfold stopMass
  rw [aux_cp_DF _ p n _ (aux_cp_measurableSet_stopsAt F n b)]
  rfl

/-- extension of a finite string by `false` -/
def aux_cp_ext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun j => if h : j < n then x ⟨j, h⟩ else false

def aux_cp_start {k : ℕ} (ℓ : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), ℓ j

def aux_cp_blk {k : ℕ} (ℓ : Fin k → ℕ) (i : Fin k) (ω : ℕ → Bool) : Fin (ℓ i) → Bool :=
  fun t => ω (aux_cp_start ℓ i + t)

theorem aux_cp_start_zero {k : ℕ} (ℓ : Fin (k+1) → ℕ) : aux_cp_start ℓ 0 = 0 := by
  simp [aux_cp_start, Fin.not_lt_zero]

theorem aux_cp_start_succ {k : ℕ} (ℓ : Fin (k+1) → ℕ) (i : Fin k) :
    aux_cp_start ℓ i.succ = ℓ 0 + aux_cp_start (Fin.tail ℓ) i := by
  unfold aux_cp_start
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.tail, Fin.succ_pos, Fin.succ_lt_succ_iff]

theorem aux_cp_ext_append_left {m N : ℕ} (y : Fin m → Bool) (z : Fin N → Bool) (t : Fin m) :
    aux_cp_ext (Fin.append y z) t = y t := by
  unfold aux_cp_ext
  rw [dif_pos (by omega)]
  have : (⟨t, by omega⟩ : Fin (m + N)) = Fin.castAdd N t := rfl
  rw [this, Fin.append_left]

theorem aux_cp_ext_append_right {m N : ℕ} (y : Fin m → Bool) (z : Fin N → Bool) (j : ℕ) :
    aux_cp_ext (Fin.append y z) (m + j) = aux_cp_ext z j := by
  unfold aux_cp_ext
  by_cases hj : j < N
  · rw [dif_pos (by omega), dif_pos hj]
    have : (⟨m + j, by omega⟩ : Fin (m + N)) = Fin.natAdd m ⟨j, hj⟩ := rfl
    rw [this, Fin.append_right]
  · rw [dif_neg (by omega), dif_neg hj]

/-- concatenation identity -/
theorem aux_cp_CI (w : Bool → ℝ≥0∞) : ∀ (k : ℕ) (ℓ : Fin k → ℕ)
    (h : (i : Fin k) → (Fin (ℓ i) → Bool) → ℝ≥0∞) (n : ℕ) (hn : ∑ i, ℓ i = n),
    ∑ x : Fin n → Bool, (∏ j, w (x j)) * ∏ i, h i (aux_cp_blk ℓ i (aux_cp_ext x)) =
      ∏ i, ∑ y : Fin (ℓ i) → Bool, (∏ t, w (y t)) * h i y := by
  intro k
  induction k with
  | zero =>
    intro ℓ h n hn
    simp at hn; subst hn
    simp
  | succ k ih =>
    intro ℓ h n hn
    rw [Fin.sum_univ_succ] at hn
    subst hn
    have hb0 : ∀ (y : Fin (ℓ 0) → Bool) (z : Fin (∑ i : Fin k, ℓ i.succ) → Bool),
        aux_cp_blk ℓ 0 (aux_cp_ext (Fin.append y z)) = y := by
      intro y z; funext t
      simp only [aux_cp_blk, aux_cp_start_zero, zero_add]
      exact aux_cp_ext_append_left y z t
    have hbs : ∀ (y : Fin (ℓ 0) → Bool) (z : Fin (∑ i : Fin k, ℓ i.succ) → Bool) (i : Fin k),
        aux_cp_blk ℓ i.succ (aux_cp_ext (Fin.append y z)) =
          aux_cp_blk (fun i => ℓ i.succ) i (aux_cp_ext z) := by
      intro y z i; funext t
      simp only [aux_cp_blk, aux_cp_start_succ, add_assoc]
      exact aux_cp_ext_append_right y z _
    have IH := ih (fun i => ℓ i.succ) (fun i => h i.succ) (∑ i : Fin k, ℓ i.succ) rfl
    beta_reduce at IH
    have key : ∀ (y : Fin (ℓ 0) → Bool) (z : Fin (∑ i : Fin k, ℓ i.succ) → Bool),
        (∏ j, w (Fin.append y z j)) * ∏ i, h i (aux_cp_blk ℓ i (aux_cp_ext (Fin.append y z))) =
        ((∏ t, w (y t)) * h 0 y) *
          ((∏ t, w (z t)) * ∏ i : Fin k, h i.succ (aux_cp_blk (fun i => ℓ i.succ) i (aux_cp_ext z))) := by
      intro y z
      rw [Fin.prod_univ_add, Fin.prod_univ_succ (f := fun i => h i _), hb0]
      simp only [Fin.append_left, Fin.append_right, hbs]
      ring
    rw [← (Fin.appendEquiv (ℓ 0) (∑ i : Fin k, ℓ i.succ)).sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => key y z).trans ?_
    rw [Fin.prod_univ_succ (f := fun i => ∑ y : Fin (ℓ i) → Bool, (∏ t, w (y t)) * h i y),
      ← IH, Finset.sum_mul_sum]

theorem aux_cp_start_eq {k : ℕ} (ℓ : Fin k → ℕ) (i : Fin k) :
    aux_cp_start ℓ i = ∑ j ∈ Finset.range i, (if h : j < k then ℓ ⟨j, h⟩ else 0) := by
  unfold aux_cp_start
  rw [Finset.sum_filter]
  set g : ℕ → ℕ := fun j => if j < (i : ℕ) then (if h : j < k then ℓ ⟨j, h⟩ else 0) else 0 with hg
  have e : ∀ a : Fin k, (if a < i then ℓ a else 0) = g a := by
    intro a
    simp only [hg, dif_pos a.isLt]
    by_cases h : a < i
    · rw [if_pos h, if_pos (Fin.lt_def.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (Fin.lt_def.mpr h'))]
  rw [Finset.sum_congr rfl (fun a _ => e a), Fin.sum_univ_eq_sum_range g k, hg,
    ← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨lt_trans h i.isLt, h⟩

theorem aux_cp_start_add_le {k : ℕ} (ℓ : Fin k → ℕ) (i : Fin k) :
    aux_cp_start ℓ i + ℓ i ≤ ∑ j, ℓ j := by
  unfold aux_cp_start
  rw [← Finset.sum_erase_add _ ℓ (Finset.mem_univ i)]
  refine Nat.add_le_add_right (Finset.sum_le_sum_of_subset ?_) _
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp [Finset.mem_erase, ne_of_lt hj]

/-- first stopping times are unique -/
theorem aux_cp_FS (G : CoinFactory) (s : G.Seed) (ω : ℕ → Bool) (m m' : ℕ) (b b' : Bool)
    (h1 : stopsAt G m b (s, fun t : Fin m => ω t)) (h2 : stopsAt G m' b' (s, fun t : Fin m' => ω t)) :
    m = m' ∧ b = b' := by
  rcases lt_trichotomy m m' with h | h | h
  · exfalso
    have := h2.2 m h
    rw [h1.1] at this
    exact Sum.inr_ne_inl this
  · subst h
    refine ⟨rfl, ?_⟩
    have := h1.1.symm.trans h2.1
    exact Sum.inr_injective this
  · exfalso
    have := h1.2 m' h
    rw [h2.1] at this
    exact Sum.inr_ne_inl this

def aux_cp_runOK (G : CoinFactory) (σ : ℕ → G.Seed) (ω : ℕ → Bool) (k : ℕ) (c : Fin k → Bool)
    (ℓ : Fin k → ℕ) : Prop :=
  ∀ i, stopsAt G (ℓ i) (c i) (σ i, aux_cp_blk ℓ i ω)

theorem aux_cp_PA (G : CoinFactory) (σ : ℕ → G.Seed) (ω : ℕ → Bool) {k k' : ℕ}
    {c : Fin k → Bool} {ℓ : Fin k → ℕ} {c' : Fin k' → Bool} {ℓ' : Fin k' → ℕ}
    (h : aux_cp_runOK G σ ω k c ℓ) (h' : aux_cp_runOK G σ ω k' c' ℓ') :
    ∀ i (hi : i < k) (hi' : i < k'), ℓ ⟨i, hi⟩ = ℓ' ⟨i, hi'⟩ ∧ c ⟨i, hi⟩ = c' ⟨i, hi'⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hi'
    have hst : aux_cp_start ℓ ⟨i, hi⟩ = aux_cp_start ℓ' ⟨i, hi'⟩ := by
      rw [aux_cp_start_eq, aux_cp_start_eq]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < i := Finset.mem_range.mp hj
      rw [dif_pos (lt_trans hj' hi), dif_pos (lt_trans hj' hi')]
      exact (ih j hj' (lt_trans hj' hi) (lt_trans hj' hi')).1
    have h1 := h ⟨i, hi⟩
    have h2 := h' ⟨i, hi'⟩
    unfold aux_cp_blk at h1 h2
    rw [hst] at h1
    exact aux_cp_FS G (σ i) (fun t => ω (aux_cp_start ℓ' ⟨i, hi'⟩ + t)) _ _ _ _ h1 h2

theorem aux_cp_Ucore (F G : CoinFactory) (sf : F.Seed) (σ : ℕ → G.Seed) (ω : ℕ → Bool)
    {k k' : ℕ} {c : Fin k → Bool} {ℓ : Fin k → ℕ} {c' : Fin k' → Bool} {ℓ' : Fin k' → ℕ}
    {b b' : Bool}
    (hr : aux_cp_runOK G σ ω k c ℓ) (hf : stopsAt F k b (sf, c))
    (hr' : aux_cp_runOK G σ ω k' c' ℓ') (hf' : stopsAt F k' b' (sf, c')) :
    (⟨k, (c, ℓ)⟩ : Σ k, (Fin k → Bool) × (Fin k → ℕ)) = ⟨k', (c', ℓ')⟩ ∧ b = b' := by
  have PA := aux_cp_PA G σ ω hr hr'
  rcases lt_trichotomy k k' with h | h | h
  · exfalso
    have h1 := hf'.2 k h
    have e : (fun i : Fin k => c' ⟨i, lt_trans i.isLt h⟩) = c := by
      funext i; exact (PA i i.isLt (lt_trans i.isLt h)).2.symm
    simp only at h1
    rw [e, hf.1] at h1
    exact Sum.inr_ne_inl h1
  · subst h
    have ec : c = c' := funext fun i => (PA i i.isLt i.isLt).2
    have eℓ : ℓ = ℓ' := funext fun i => (PA i i.isLt i.isLt).1
    subst ec; subst eℓ
    refine ⟨rfl, ?_⟩
    exact Sum.inr_injective (hf.1.symm.trans hf'.1)
  · exfalso
    have h1 := hf.2 k' h
    have e : (fun i : Fin k' => c ⟨i, lt_trans i.isLt h⟩) = c' := by
      funext i; exact (PA i (lt_trans i.isLt h) i.isLt).2
    simp only at h1
    rw [e, hf'.1] at h1
    exact Sum.inr_ne_inl h1

def aux_cp_P (F G : CoinFactory) (n : ℕ) (b : Bool) (sf : F.Seed) (σ : ℕ → G.Seed)
    (ω : ℕ → Bool) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Bool) (ℓ : Fin k → ℕ), ∑ i, ℓ i = n ∧ aux_cp_runOK G σ ω k c ℓ ∧
    stopsAt F k b (sf, c)

theorem aux_cp_U (F G : CoinFactory) (sf : F.Seed) (σ : ℕ → G.Seed) (ω : ℕ → Bool)
    {n n' : ℕ} {b b' : Bool} (h : aux_cp_P F G n b sf σ ω) (h' : aux_cp_P F G n' b' sf σ ω) :
    n = n' ∧ b = b' := by
  obtain ⟨k, c, ℓ, hn, hr, hf⟩ := h
  obtain ⟨k', c', ℓ', hn', hr', hf'⟩ := h'
  obtain ⟨he, hb⟩ := aux_cp_Ucore F G sf σ ω hr hf hr' hf'
  refine ⟨?_, hb⟩
  rw [← hn, ← hn']
  cases he
  rfl

theorem aux_cp_runOK_local (G : CoinFactory) (σ : ℕ → G.Seed) (ω ω' : ℕ → Bool) {k : ℕ}
    (c : Fin k → Bool) (ℓ : Fin k → ℕ) (n : ℕ) (hn : ∑ i, ℓ i = n)
    (hω : ∀ m < n, ω m = ω' m) :
    aux_cp_runOK G σ ω k c ℓ ↔ aux_cp_runOK G σ ω' k c ℓ := by
  have hb : ∀ i, aux_cp_blk ℓ i ω = aux_cp_blk ℓ i ω' := by
    intro i; funext t
    unfold aux_cp_blk
    apply hω
    have := aux_cp_start_add_le ℓ i
    have := t.isLt
    omega
  simp only [aux_cp_runOK, hb]

theorem aux_cp_P_local (F G : CoinFactory) (n : ℕ) (b : Bool) (sf : F.Seed) (σ : ℕ → G.Seed)
    (ω ω' : ℕ → Bool) (hω : ∀ m < n, ω m = ω' m) :
    aux_cp_P F G n b sf σ ω ↔ aux_cp_P F G n b sf σ ω' := by
  unfold aux_cp_P
  constructor
  · rintro ⟨k, c, ℓ, hn, hr, hf⟩
    exact ⟨k, c, ℓ, hn, (aux_cp_runOK_local G σ ω ω' c ℓ n hn hω).mp hr, hf⟩
  · rintro ⟨k, c, ℓ, hn, hr, hf⟩
    exact ⟨k, c, ℓ, hn, (aux_cp_runOK_local G σ ω ω' c ℓ n hn hω).mpr hr, hf⟩

theorem aux_cp_meas_P (F G : CoinFactory) (n : ℕ) (b : Bool) :
    MeasurableSet {h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) |
      aux_cp_P F G n b h.1.1 h.1.2 (aux_cp_ext h.2)} := by
  have e : {h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) |
      aux_cp_P F G n b h.1.1 h.1.2 (aux_cp_ext h.2)} =
      ⋃ k, ⋃ c : Fin k → Bool, ⋃ ℓ : Fin k → ℕ,
        ({_h | ∑ i, ℓ i = n} ∩ ({h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) |
          stopsAt F k b (h.1.1, c)} ∩ ⋂ i, {h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) |
          stopsAt G (ℓ i) (c i) (h.1.2 i, aux_cp_blk ℓ i (aux_cp_ext h.2))})) := by
    ext h
    simp only [Set.mem_ofPred_eq, aux_cp_P, aux_cp_runOK, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
    constructor
    · rintro ⟨k, c, ℓ, h1, h2, h3⟩; exact ⟨k, c, ℓ, h1, h3, h2⟩
    · rintro ⟨k, c, ℓ, h1, h3, h2⟩; exact ⟨k, c, ℓ, h1, h2, h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun ℓ =>
    (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_))
  · have hm : Measurable fun h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) => (h.1.1, c) :=
      measurable_fst.fst.prodMk measurable_const
    exact hm (aux_cp_measurableSet_stopsAt F k b)
  · have hm : Measurable fun h : (F.Seed × (ℕ → G.Seed)) × (Fin n → Bool) =>
        (h.1.2 i, aux_cp_blk ℓ i (aux_cp_ext h.2)) :=
      ((measurable_pi_apply (i : ℕ)).comp measurable_fst.snd).prodMk
        ((measurable_of_countable (fun x : Fin n → Bool => aux_cp_blk ℓ i (aux_cp_ext x))).comp
          measurable_snd)
    exact hm (aux_cp_measurableSet_stopsAt G (ℓ i) (c i))

open Classical in
def aux_cp_comp (F G : CoinFactory) : CoinFactory where
  Seed := F.Seed × (ℕ → G.Seed)
  seedMS := inferInstance
  seedLaw := F.seedLaw.prod (Measure.infinitePi fun _ : ℕ => G.seedLaw)
  seed_probability := by
    have := F.seed_probability; have := G.seed_probability; infer_instance
  decision n h :=
    if aux_cp_P F G n true h.1.1 h.1.2 (aux_cp_ext h.2) then Sum.inr true
    else if aux_cp_P F G n false h.1.1 h.1.2 (aux_cp_ext h.2) then Sum.inr false
    else Sum.inl ()
  measurable_decision n :=
    Measurable.ite (aux_cp_meas_P F G n true) measurable_const
      (Measurable.ite (aux_cp_meas_P F G n false) measurable_const measurable_const)

theorem aux_cp_dec (F G : CoinFactory) (m : ℕ) (h : (aux_cp_comp F G).Seed × (Fin m → Bool))
    (b : Bool) :
    (aux_cp_comp F G).decision m h = Sum.inr b ↔ aux_cp_P F G m b h.1.1 h.1.2 (aux_cp_ext h.2) := by
  classical
  have hex : ¬ (aux_cp_P F G m true h.1.1 h.1.2 (aux_cp_ext h.2) ∧
      aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2)) := by
    rintro ⟨h1, h2⟩
    exact absurd (aux_cp_U F G _ _ _ h1 h2).2 (by decide)
  show (if aux_cp_P F G m true h.1.1 h.1.2 (aux_cp_ext h.2) then Sum.inr true
    else if aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2) then Sum.inr false
    else Sum.inl ()) = Sum.inr b ↔ _
  cases b
  · by_cases h1 : aux_cp_P F G m true h.1.1 h.1.2 (aux_cp_ext h.2)
    · have h2 : ¬ aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2) := fun h2 => hex ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2) <;> simp [h1, h2]
  · by_cases h1 : aux_cp_P F G m true h.1.1 h.1.2 (aux_cp_ext h.2)
    · simp [h1]
    · by_cases h2 : aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2) <;> simp [h1, h2]

theorem aux_cp_dec_inl (F G : CoinFactory) (m : ℕ) (h : (aux_cp_comp F G).Seed × (Fin m → Bool)) :
    (aux_cp_comp F G).decision m h = Sum.inl () ↔
      ¬ aux_cp_P F G m true h.1.1 h.1.2 (aux_cp_ext h.2) ∧
      ¬ aux_cp_P F G m false h.1.1 h.1.2 (aux_cp_ext h.2) := by
  rw [← aux_cp_dec, ← aux_cp_dec]
  rcases (aux_cp_comp F G).decision m h with u | b
  · simp
  · cases b <;> simp

theorem aux_cp_stops (F G : CoinFactory) (n : ℕ) (b : Bool)
    (h : (aux_cp_comp F G).Seed × (Fin n → Bool)) :
    stopsAt (aux_cp_comp F G) n b h ↔ aux_cp_P F G n b h.1.1 h.1.2 (aux_cp_ext h.2) := by
  constructor
  · intro hs; exact (aux_cp_dec F G n h b).mp hs.1
  · intro hP
    refine ⟨(aux_cp_dec F G n h b).mpr hP, fun j hj => ?_⟩
    rw [aux_cp_dec_inl]
    have hloc : ∀ b', aux_cp_P F G j b' h.1.1 h.1.2
        (aux_cp_ext (fun i : Fin j => h.2 ⟨i, lt_trans i.isLt hj⟩)) →
        aux_cp_P F G j b' h.1.1 h.1.2 (aux_cp_ext h.2) := by
      intro b' hb'
      refine (aux_cp_P_local F G j b' _ _ _ _ ?_).mp hb'
      intro m hm
      simp [aux_cp_ext, hm, lt_trans hm hj]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · exact absurd (aux_cp_U F G _ _ _ (hloc true h1) hP).1 (by omega)
    · exact absurd (aux_cp_U F G _ _ _ (hloc false h1) hP).1 (by omega)

abbrev aux_cp_Idx := Σ k : ℕ, (Fin k → Bool) × (Fin k → ℕ)

def aux_cp_Z (F G : CoinFactory) (n : ℕ) (b : Bool) (ω : ℕ → Bool) (I : aux_cp_Idx) :
    Set (F.Seed × (ℕ → G.Seed)) :=
  {s | ∑ i, I.2.2 i = n ∧ stopsAt F I.1 b (s.1, I.2.1) ∧ aux_cp_runOK G s.2 ω I.1 I.2.1 I.2.2}

theorem aux_cp_cyl (G : CoinFactory) (k : ℕ) (B : Fin k → Set G.Seed)
    (hB : ∀ i, MeasurableSet (B i)) :
    Measure.infinitePi (fun _ : ℕ => G.seedLaw) {σ | ∀ i : Fin k, σ i ∈ B i} =
      ∏ i, G.seedLaw (B i) := by
  have := G.seed_probability
  set t : ℕ → Set G.Seed := fun j => if h : j < k then B ⟨j, h⟩ else Set.univ with ht
  have e : {σ : ℕ → G.Seed | ∀ i : Fin k, σ i ∈ B i} = Set.pi (↑(Finset.range k)) t := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, ht]
    constructor
    · intro h j hj; rw [dif_pos hj]; exact h ⟨j, hj⟩
    · intro h i; have := h i i.isLt; rwa [dif_pos i.isLt] at this
  rw [e, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range (fun j => G.seedLaw (t j)) k]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [ht]
  · intro j _
    simp only [ht]
    split_ifs
    · exact hB _
    · exact MeasurableSet.univ

theorem aux_cp_Z_meas (F G : CoinFactory) (n : ℕ) (b : Bool) (ω : ℕ → Bool) (I : aux_cp_Idx) :
    (F.seedLaw.prod (Measure.infinitePi fun _ : ℕ => G.seedLaw)) (aux_cp_Z F G n b ω I) =
      if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 b (sf, I.2.1)} *
        ∏ i, G.seedLaw {σ | stopsAt G (I.2.2 i) (I.2.1 i) (σ, aux_cp_blk I.2.2 i ω)} else 0 := by
  have := F.seed_probability; have := G.seed_probability
  obtain ⟨k, c, ℓ⟩ := I
  by_cases hn : ∑ i, ℓ i = n
  · rw [if_pos hn]
    have e : aux_cp_Z F G n b ω ⟨k, (c, ℓ)⟩ =
        {sf | stopsAt F k b (sf, c)} ×ˢ
          {σ : ℕ → G.Seed | ∀ i : Fin k, σ i ∈ {s | stopsAt G (ℓ i) (c i) (s, aux_cp_blk ℓ i ω)}} := by
      ext s; simp [aux_cp_Z, aux_cp_runOK, hn]
    rw [e, Measure.prod_prod, aux_cp_cyl]
    intro i
    have hm : Measurable fun s : G.Seed => (s, aux_cp_blk ℓ i ω) := measurable_id.prodMk measurable_const
    exact hm (aux_cp_measurableSet_stopsAt G (ℓ i) (c i))
  · rw [if_neg hn]
    have e : aux_cp_Z F G n b ω ⟨k, (c, ℓ)⟩ = ∅ := by
      ext s; simp [aux_cp_Z, hn]
    rw [e, measure_empty]

theorem aux_cp_Z_measurable (F G : CoinFactory) (n : ℕ) (b : Bool) (ω : ℕ → Bool) (I : aux_cp_Idx) :
    MeasurableSet (aux_cp_Z F G n b ω I) := by
  obtain ⟨k, c, ℓ⟩ := I
  have e : aux_cp_Z F G n b ω ⟨k, (c, ℓ)⟩ = {_s | ∑ i, ℓ i = n} ∩
      ({s : F.Seed × (ℕ → G.Seed) | stopsAt F k b (s.1, c)} ∩
        ⋂ i, {s : F.Seed × (ℕ → G.Seed) | stopsAt G (ℓ i) (c i) (s.2 i, aux_cp_blk ℓ i ω)}) := by
    ext s; simp [aux_cp_Z, aux_cp_runOK]
  rw [e]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_))
  · exact (measurable_fst.prodMk measurable_const) (aux_cp_measurableSet_stopsAt F k b)
  · have hm : Measurable fun s : F.Seed × (ℕ → G.Seed) => (s.2 (i : ℕ), aux_cp_blk ℓ i ω) :=
      ((measurable_pi_apply (i : ℕ)).comp measurable_snd).prodMk measurable_const
    exact hm (aux_cp_measurableSet_stopsAt G (ℓ i) (c i))

theorem aux_cp_formula (F G : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (aux_cp_comp F G) p n b = ∑' I : aux_cp_Idx,
      if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 b (sf, I.2.1)} *
        ∏ i, stopMass G p (I.2.2 i) (I.2.1 i) else 0 := by
  rw [aux_cp_stopMass_DF]
  have hset : ∀ x : Fin n → Bool,
      {s : F.Seed × (ℕ → G.Seed) | stopsAt (aux_cp_comp F G) n b (s, x)} =
      ⋃ I, aux_cp_Z F G n b (aux_cp_ext x) I := by
    intro x; ext s
    rw [Set.mem_iUnion]
    show stopsAt (aux_cp_comp F G) n b (s, x) ↔ ∃ I, s ∈ aux_cp_Z F G n b (aux_cp_ext x) I
    rw [aux_cp_stops]
    constructor
    · rintro ⟨k, c, ℓ, h1, h2, h3⟩; exact ⟨⟨k, (c, ℓ)⟩, h1, h3, h2⟩
    · rintro ⟨⟨k, c, ℓ⟩, h1, h3, h2⟩; exact ⟨k, c, ℓ, h1, h2, h3⟩
  have hdisj : ∀ x : Fin n → Bool, Pairwise (Function.onFun Disjoint (aux_cp_Z F G n b (aux_cp_ext x))) := by
    intro x I J hIJ
    show Disjoint (aux_cp_Z F G n b (aux_cp_ext x) I) (aux_cp_Z F G n b (aux_cp_ext x) J)
    rw [Set.disjoint_left]
    intro s hI hJ
    apply hIJ
    obtain ⟨k, c, ℓ⟩ := I
    obtain ⟨k', c', ℓ'⟩ := J
    exact (aux_cp_Ucore F G s.1 s.2 _ hI.2.2 hI.2.1 hJ.2.2 hJ.2.1).1
  have hmeas : ∀ x : Fin n → Bool, (aux_cp_comp F G).seedLaw
      {s | stopsAt (aux_cp_comp F G) n b (s, x)} = ∑' I : aux_cp_Idx,
      if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 b (sf, I.2.1)} *
        ∏ i, G.seedLaw {σ | stopsAt G (I.2.2 i) (I.2.1 i) (σ, aux_cp_blk I.2.2 i (aux_cp_ext x))}
        else 0 := by
    intro x
    show (F.seedLaw.prod (Measure.infinitePi fun _ : ℕ => G.seedLaw))
      {s : F.Seed × (ℕ → G.Seed) | stopsAt (aux_cp_comp F G) n b (s, x)} = _
    rw [hset, measure_iUnion (hdisj x) (aux_cp_Z_measurable F G n b _)]
    exact tsum_congr fun I => aux_cp_Z_meas F G n b _ I
  rw [Finset.sum_congr rfl (fun x _ => by rw [hmeas x])]
  rw [Finset.sum_congr rfl (fun x _ => ENNReal.tsum_mul_left.symm)]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun I => ?_
  by_cases hn : ∑ i, I.2.2 i = n
  · simp only [if_pos hn]
    have hCI := aux_cp_CI (fun b => coinLaw p {b}) I.1 I.2.2
      (fun i y => G.seedLaw {σ | stopsAt G (I.2.2 i) (I.2.1 i) (σ, y)}) n hn
    rw [Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _), ← Finset.mul_sum, hCI]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [aux_cp_stopMass_DF]
  · simp [if_neg hn]

theorem aux_cp_tsum_prod (k : ℕ) (s : Fin k → ℕ → ℝ≥0∞) :
    ∑' ℓ : Fin k → ℕ, ∏ i, s i (ℓ i) = ∏ i, ∑' m, s i m := by
  induction k with
  | zero => rw [(hasSum_unique _).tsum_eq]; simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem aux_cp_tsum_prod_weighted (k : ℕ) (s : Fin k → ℕ → ℝ≥0∞) :
    ∑' ℓ : Fin k → ℕ, ((∑ i, ℓ i : ℕ) : ℝ≥0∞) * ∏ i, s i (ℓ i) =
      ∑ i, (∑' m : ℕ, (m : ℝ≥0∞) * s i m) * ∏ j ∈ Finset.univ.erase i, ∑' m, s j m := by
  simp only [Nat.cast_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  refine Finset.sum_congr rfl fun i _ => ?_
  classical
  have hoth : ∀ ℓ : Fin k → ℕ, ∏ j ∈ Finset.univ.erase i,
      Function.update s i (fun m => (m : ℝ≥0∞) * s i m) j (ℓ j) = ∏ j ∈ Finset.univ.erase i, s j (ℓ j) :=
    fun ℓ => Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have h1 : ∀ ℓ : Fin k → ℕ, (ℓ i : ℝ≥0∞) * ∏ j, s j (ℓ j) =
      ∏ j, Function.update s i (fun m => (m : ℝ≥0∞) * s i m) j (ℓ j) := by
    intro ℓ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hoth]
    simp [mul_assoc]
  simp_rw [h1, aux_cp_tsum_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
  simp

theorem aux_cpW_sum_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin (n+1) → Bool) → M) :
    ∑ c : Fin (n+1) → Bool, f c = ∑ c : Fin n → Bool, ∑ x : Bool, f (Fin.snoc c x) := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type_right]
  rfl

theorem aux_cpW_erase_ite {n : ℕ} (f : Fin n → ℝ≥0∞) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then 1 else f j) (Finset.mem_univ i)]
  simp only [if_true, one_mul]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hj)]

theorem aux_cpW_W_snoc (π : Bool → ℝ≥0∞) (n : ℕ) (c : Fin n → Bool) (x : Bool) :
    ∏ i, π ((Fin.snoc c x : Fin (n+1) → Bool) i) = (∏ i, π (c i)) * π x := by
  rw [Fin.prod_univ_castSucc]; simp

theorem aux_cpW_W'_snoc (π κ : Bool → ℝ≥0∞) (n : ℕ) (c : Fin n → Bool) (x : Bool) :
    ∑ i, κ ((Fin.snoc c x : Fin (n+1) → Bool) i) *
        ∏ j ∈ Finset.univ.erase i, π ((Fin.snoc c x : Fin (n+1) → Bool) j) =
      (∑ i, κ (c i) * ∏ j ∈ Finset.univ.erase i, π (c j)) * π x + κ x * ∏ i, π (c i) := by
  simp only [aux_cpW_erase_ite]
  rw [Fin.sum_univ_castSucc, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_castSucc]
    simp [Fin.castSucc_inj, mul_assoc, (Fin.castSucc_lt_last i).ne']
  · rw [Fin.prod_univ_castSucc]
    simp [(Fin.castSucc_lt_last _).ne]

theorem aux_cpW_le_one (a r : (k : ℕ) → (Fin k → Bool) → ℝ≥0∞)
    (hr0 : ∀ c, r 0 c = 1)
    (hrec : ∀ k c x, r k c = a k c + r (k+1) (Fin.snoc c x)) :
    ∀ k c, r k c ≤ 1 := by
  intro k
  induction k with
  | zero => intro c; rw [hr0]
  | succ k ih =>
    intro c
    have h := hrec k (Fin.init c) (c (Fin.last k))
    rw [Fin.snoc_init_self] at h
    calc r (k+1) c ≤ a k (Fin.init c) + r (k+1) c := le_add_self
      _ = r k (Fin.init c) := h.symm
      _ ≤ 1 := ih _

theorem aux_cpW_indep (a r : (k : ℕ) → (Fin k → Bool) → ℝ≥0∞)
    (hr0 : ∀ c, r 0 c = 1)
    (hrec : ∀ k c x, r k c = a k c + r (k+1) (Fin.snoc c x)) (k : ℕ) (c : Fin k → Bool)
    (x : Bool) : r (k+1) (Fin.snoc c x) = r (k+1) (Fin.snoc c false) := by
  have h1 := hrec k c x
  have h2 := hrec k c false
  have hfin : a k c ≠ ⊤ := by
    have := aux_cpW_le_one a r hr0 hrec k c
    have : a k c ≤ 1 := le_trans (by rw [h1]; exact le_self_add) this
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  exact (ENNReal.add_right_inj hfin).1 (h1.symm.trans h2)

theorem aux_cp_wald (a r : (k : ℕ) → (Fin k → Bool) → ℝ≥0∞) (π κ : Bool → ℝ≥0∞)
    (hr0 : ∀ c, r 0 c = 1)
    (hrec : ∀ k c x, r k c = a k c + r (k+1) (Fin.snoc c x))
    (hπ : π false + π true = 1)
    (hterm : ∑' k, ∑ c : Fin k → Bool, a k c * ∏ i, π (c i) = 1) :
    ∑' k, ∑ c : Fin k → Bool, a k c * ∑ i : Fin k, κ (c i) * ∏ j ∈ Finset.univ.erase i, π (c j) ≤
      (κ false + κ true) * ∑' k : ℕ, (k : ℝ≥0∞) * ∑ c : Fin k → Bool, a k c * ∏ i, π (c i) := by
  set K := κ false + κ true with hK
  set W : (n : ℕ) → (Fin n → Bool) → ℝ≥0∞ := fun n c => ∏ i, π (c i) with hW
  set W' : (n : ℕ) → (Fin n → Bool) → ℝ≥0∞ :=
    fun n c => ∑ i : Fin n, κ (c i) * ∏ j ∈ Finset.univ.erase i, π (c j) with hW'
  set P : ℕ → ℝ≥0∞ := fun n => ∑ c : Fin n → Bool, a n c * W n c with hP
  set A : ℕ → ℝ≥0∞ := fun n => ∑ c : Fin n → Bool, a n c * W' n c with hA
  set R : ℕ → ℝ≥0∞ := fun n => ∑ c : Fin n → Bool, r n c * W n c with hR
  set Φ : ℕ → ℝ≥0∞ := fun n => ∑ c : Fin n → Bool, r n c * W' n c with hΦ
  have hs : ∀ n (c : Fin n → Bool) x, r (n+1) (Fin.snoc c x) = r (n+1) (Fin.snoc c false) :=
    aux_cpW_indep a r hr0 hrec
  -- one-step identities
  have hRstep : ∀ n, R n = P n + R (n+1) := by
    intro n
    simp only [hR, hP]
    rw [aux_cpW_sum_snoc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [hW, aux_cpW_W_snoc, Fintype.sum_bool, hs n c true]
    rw [hrec n c false]
    have : r (n+1) (Fin.snoc c false) * ((∏ i, π (c i)) * π true) +
        r (n+1) (Fin.snoc c false) * ((∏ i, π (c i)) * π false) =
        r (n+1) (Fin.snoc c false) * (∏ i, π (c i)) * (π false + π true) := by ring
    rw [this, hπ, mul_one, add_mul]
  have hΦstep : ∀ n, Φ n + K * R (n+1) = A n + Φ (n+1) := by
    intro n
    simp only [hR, hΦ, hA]
    rw [aux_cpW_sum_snoc, aux_cpW_sum_snoc, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [hW, hW', aux_cpW_W_snoc, aux_cpW_W'_snoc, Fintype.sum_bool, hs n c true]
    rw [hrec n c false]
    set s := r (n+1) (Fin.snoc c false)
    set X := ∑ i, κ (c i) * ∏ j ∈ Finset.univ.erase i, π (c j)
    set Y := ∏ i, π (c i)
    have e1 : s * (X * π true + κ true * Y) + s * (X * π false + κ false * Y) =
        s * X * (π false + π true) + K * (s * Y) := by rw [hK]; ring
    have e2 : K * (s * (Y * π true) + s * (Y * π false)) = K * (s * Y) * (π false + π true) := by
      ring
    rw [e1, e2, hπ, mul_one, mul_one, add_mul]
    ring
  -- telescoping
  have hRtel : ∀ N, ∑ n ∈ Finset.range N, P n + R N = 1 := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, hR, hW, hr0]
      simp
    | succ N ih => rw [Finset.sum_range_succ, add_assoc, ← hRstep, ih]
  have hΦtel : ∀ N, ∑ n ∈ Finset.range N, A n + Φ N = K * ∑ n ∈ Finset.range N, R (n+1) := by
    intro N
    induction N with
    | zero => simp [hΦ, hW']
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, ← hΦstep, ← add_assoc, ih,
        mul_add]
  have hRsum : ∀ N, ∑ n ∈ Finset.range N, R (n+1) =
      ∑ n ∈ Finset.range (N+1), (n : ℝ≥0∞) * P n + (N : ℝ≥0∞) * R (N+1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N+1), hRstep (N+1)]
      push_cast
      ring
  have hPsum : ∑' n, P n = 1 := hterm
  have htail : ∀ M, R M = ∑' j, P (j + M) := by
    intro M
    have h1 := hRtel M
    have h2 : ∑ n ∈ Finset.range M, P n + ∑' j, P (j + M) = 1 := by
      rw [ENNReal.summable.sum_add_tsum_nat_add', hPsum]
    have hfin : ∑ n ∈ Finset.range M, P n ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
    exact (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)
  -- conclude
  show ∑' n, A n ≤ K * ∑' k : ℕ, (k : ℝ≥0∞) * P k
  refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
  calc ∑ n ∈ Finset.range N, A n ≤ ∑ n ∈ Finset.range N, A n + Φ N := le_self_add
    _ = K * ∑ n ∈ Finset.range N, R (n+1) := hΦtel N
    _ ≤ K * ∑' k : ℕ, (k : ℝ≥0∞) * P k := by
      gcongr
      rw [hRsum N, htail (N+1),
        ← ENNReal.summable.sum_add_tsum_nat_add' (f := fun k : ℕ => (k : ℝ≥0∞) * P k) (k := N+1),
        ← ENNReal.tsum_mul_left]
      gcongr with j
      omega

theorem aux_cp_sigma_split (f : aux_cp_Idx → ℝ≥0∞) :
    ∑' I : aux_cp_Idx, f I = ∑' k : ℕ, ∑ c : Fin k → Bool, ∑' ℓ : Fin k → ℕ, f ⟨k, (c, ℓ)⟩ := by
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_prod' (f := fun cl : (Fin k → Bool) × (Fin k → ℕ) => f ⟨k, cl⟩), tsum_fintype]

theorem aux_cp_sumN (F G : CoinFactory) (p : ℝ) (b : Bool) :
    ∑' n, stopMass (aux_cp_comp F G) p n b = ∑' k : ℕ, ∑ c : Fin k → Bool,
      F.seedLaw {sf | stopsAt F k b (sf, c)} * ∏ i, ∑' m, stopMass G p m (c i) := by
  simp only [aux_cp_formula]
  rw [ENNReal.tsum_comm]
  have h1 : ∀ I : aux_cp_Idx, (∑' n, if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 b (sf, I.2.1)} *
      ∏ i, stopMass G p (I.2.2 i) (I.2.1 i) else 0) = F.seedLaw {sf | stopsAt F I.1 b (sf, I.2.1)} *
      ∏ i, stopMass G p (I.2.2 i) (I.2.1 i) := by
    intro I
    rw [tsum_eq_single (∑ i, I.2.2 i)]
    · simp
    · intro n hn; rw [if_neg (Ne.symm hn)]
  simp only [h1]
  rw [aux_cp_sigma_split]
  refine tsum_congr fun k => Finset.sum_congr rfl fun c _ => ?_
  simp only
  rw [ENNReal.tsum_mul_left, aux_cp_tsum_prod k (fun i m => stopMass G p m (c i))]

theorem aux_cp_costN (F G : CoinFactory) (p : ℝ) :
    ∑' n : ℕ, (n : ℝ≥0∞) * (stopMass (aux_cp_comp F G) p n false +
      stopMass (aux_cp_comp F G) p n true) = ∑' k : ℕ, ∑ c : Fin k → Bool,
      (F.seedLaw {sf | stopsAt F k false (sf, c)} + F.seedLaw {sf | stopsAt F k true (sf, c)}) *
      ∑ i, (∑' m : ℕ, (m : ℝ≥0∞) * stopMass G p m (c i)) *
        ∏ j ∈ Finset.univ.erase i, ∑' m, stopMass G p m (c j) := by
  simp only [aux_cp_formula]
  simp only [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  have h1 : ∀ I : aux_cp_Idx, (∑' n : ℕ, (n : ℝ≥0∞) *
      ((if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 false (sf, I.2.1)} *
        ∏ i, stopMass G p (I.2.2 i) (I.2.1 i) else 0) +
      (if ∑ i, I.2.2 i = n then F.seedLaw {sf | stopsAt F I.1 true (sf, I.2.1)} *
        ∏ i, stopMass G p (I.2.2 i) (I.2.1 i) else 0))) =
      (F.seedLaw {sf | stopsAt F I.1 false (sf, I.2.1)} + F.seedLaw {sf | stopsAt F I.1 true (sf, I.2.1)}) *
        (((∑ i, I.2.2 i : ℕ) : ℝ≥0∞) * ∏ i, stopMass G p (I.2.2 i) (I.2.1 i)) := by
    intro I
    rw [tsum_eq_single (∑ i, I.2.2 i)]
    · simp only [if_true]; ring
    · intro n hn; rw [if_neg (Ne.symm hn), if_neg (Ne.symm hn)]; simp
  simp only [h1]
  rw [aux_cp_sigma_split]
  refine tsum_congr fun k => Finset.sum_congr rfl fun c _ => ?_
  simp only
  rw [ENNReal.tsum_mul_left, aux_cp_tsum_prod_weighted k (fun i m => stopMass G p m (c i))]

def aux_cp_reach (F : CoinFactory) (k : ℕ) (c : Fin k → Bool) : Set F.Seed :=
  {sf | ∀ j (hj : j < k), F.decision j (sf, fun i => c ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}

theorem aux_cp_reach_meas (F : CoinFactory) (k : ℕ) (c : Fin k → Bool) :
    MeasurableSet (aux_cp_reach F k c) := by
  have e : aux_cp_reach F k c = ⋂ j, ⋂ (hj : j < k),
      {sf | F.decision j (sf, fun i => c ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()} := by
    ext sf; simp [aux_cp_reach]
  rw [e]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
  exact ((F.measurable_decision j).comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton _)

theorem aux_cp_reach_rec (F : CoinFactory) (k : ℕ) (c : Fin k → Bool) (x : Bool) :
    F.seedLaw (aux_cp_reach F k c) = (F.seedLaw {sf | stopsAt F k false (sf, c)} +
      F.seedLaw {sf | stopsAt F k true (sf, c)}) + F.seedLaw (aux_cp_reach F (k+1) (Fin.snoc c x)) := by
  have hpre : ∀ j (hj : j < k + 1) (hjk : j ≤ k),
      (fun i : Fin j => (Fin.snoc c x : Fin (k+1) → Bool) ⟨i, lt_trans i.isLt hj⟩) =
        fun i : Fin j => c ⟨i, lt_of_lt_of_le i.isLt hjk⟩ := by
    intro j hj hjk; funext i
    have hi : (i : ℕ) < k := lt_of_lt_of_le i.isLt hjk
    have : (⟨i, lt_trans i.isLt hj⟩ : Fin (k+1)) = Fin.castSucc ⟨i, hi⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  have hR' : aux_cp_reach F (k+1) (Fin.snoc c x) =
      aux_cp_reach F k c ∩ {sf | F.decision k (sf, c) = Sum.inl ()} := by
    ext sf
    simp only [aux_cp_reach, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j (by omega); rwa [hpre j (by omega) hj.le] at this
      · have := h k (by omega); rwa [hpre k (by omega) le_rfl] at this
    · rintro ⟨h1, h2⟩ j hj
      rw [hpre j hj (by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exact h1 j hjk
      · have : j = k := by omega
        subst this; exact h2
  have hS : ∀ b, {sf | stopsAt F k b (sf, c)} =
      aux_cp_reach F k c ∩ {sf | F.decision k (sf, c) = Sum.inr b} := by
    intro b; ext sf
    simp only [stopsAt, aux_cp_reach, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hdm : ∀ v, MeasurableSet {sf : F.Seed | F.decision k (sf, c) = v} := fun v =>
    ((F.measurable_decision k).comp (measurable_id.prodMk measurable_const))
      (measurableSet_singleton _)
  have hsplit : aux_cp_reach F k c = ({sf | stopsAt F k false (sf, c)} ∪
      {sf | stopsAt F k true (sf, c)}) ∪ aux_cp_reach F (k+1) (Fin.snoc c x) := by
    rw [hS, hS, hR', ← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left]
    symm
    rw [Set.inter_eq_left]
    intro sf _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases F.decision k (sf, c) with u | b
    · right; rfl
    · left; cases b
      · left; rfl
      · right; rfl
  conv_lhs => rw [hsplit]
  rw [measure_union, measure_union]
  · rw [Set.disjoint_left]
    intro sf h1 h2
    rw [hS] at h1; rw [hS] at h2
    have := h1.2.symm.trans h2.2
    exact absurd (Sum.inr_injective this) (by decide)
  · rw [hS]; exact (aux_cp_reach_meas F k c).inter (hdm _)
  · rw [Set.disjoint_left]
    intro sf h1 h2
    rw [hR'] at h2
    rcases h1 with h1 | h1 <;> rw [hS] at h1
    · have := h1.2.symm.trans h2.2; exact Sum.inr_ne_inl this
    · have := h1.2.symm.trans h2.2; exact Sum.inr_ne_inl this
  · exact aux_cp_reach_meas F (k+1) _

theorem aux_cp_coin_true (q : ℝ) : coinLaw q {true} = ENNReal.ofReal q := by simp [coinLaw]
theorem aux_cp_coin_false (q : ℝ) : coinLaw q {false} = ENNReal.ofReal (1 - q) := by simp [coinLaw]

/-- weights against F's own stop masses -/
theorem aux_cp_Fsum (F : CoinFactory) (q : ℝ) (k : ℕ) (b : Bool) :
    ∑ c : Fin k → Bool, F.seedLaw {sf | stopsAt F k b (sf, c)} * ∏ i, coinLaw q {c i} =
      stopMass F q k b := by
  rw [aux_cp_stopMass_DF]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem solution (S T : Set ℝ) (f g : ℝ → ℝ) (hS : S ⊆ Set.Icc 0 1)
    (hT : T ⊆ Set.Icc 0 1)
    (hf : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ T,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hg : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (g p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hgT : ∀ p ∈ S, g p ∈ T) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f (g p)) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  obtain ⟨F, Cf, hF⟩ := hf
  obtain ⟨G, Cg, hG⟩ := hg
  refine ⟨aux_cp_comp F G, max Cg 0 * max Cf 0, fun p hp => ?_⟩
  set q := g p with hqdef
  have hqT : q ∈ T := hgT p hp
  have hq01 := hT hqT
  obtain ⟨hFterm, hFtrue, hFcost⟩ := hF q hqT
  obtain ⟨hGterm, hGtrue, hGcost⟩ := hG p hp
  -- the g-output law
  set π : Bool → ℝ≥0∞ := fun c => ∑' m, stopMass G p m c with hπdef
  have hπsum : π false + π true = 1 := by
    simp only [hπdef]; rw [← ENNReal.tsum_add]; exact hGterm
  have hπT : π true = ENNReal.ofReal q := hGtrue
  have hπ : ∀ c, π c = coinLaw q {c} := by
    intro c; cases c
    · rw [aux_cp_coin_false, ENNReal.ofReal_sub _ hq01.1, ENNReal.ofReal_one]
      rw [hπT] at hπsum
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hπsum
    · rw [aux_cp_coin_true, hπT]
  have hsumN : ∀ b, ∑' n, stopMass (aux_cp_comp F G) p n b = ∑' k, stopMass F q k b := by
    intro b
    rw [aux_cp_sumN]
    refine tsum_congr fun k => ?_
    refine (Finset.sum_congr rfl fun c _ => ?_).trans (aux_cp_Fsum F q k b)
    congr 1
    exact Finset.prod_congr rfl fun i _ => hπ (c i)
  refine ⟨?_, ?_, ?_⟩
  · unfold factoryTerminates
    rw [ENNReal.tsum_add, hsumN, hsumN, ← ENNReal.tsum_add]
    exact hFterm
  · unfold factoryTrue
    rw [hsumN]; exact hFtrue
  · unfold factoryCost
    rw [aux_cp_costN]
    set a : (k : ℕ) → (Fin k → Bool) → ℝ≥0∞ := fun k c =>
      F.seedLaw {sf | stopsAt F k false (sf, c)} + F.seedLaw {sf | stopsAt F k true (sf, c)} with ha
    set κ : Bool → ℝ≥0∞ := fun c => ∑' m : ℕ, (m : ℝ≥0∞) * stopMass G p m c with hκ
    have hF1 := F.seed_probability
    have hW := aux_cp_wald a (fun k c => F.seedLaw (aux_cp_reach F k c)) π κ
      (fun c => by
        have : aux_cp_reach F 0 c = Set.univ := by
          ext sf; simp [aux_cp_reach]
        simp [this])
      (fun k c x => aux_cp_reach_rec F k c x) hπsum
      (by
        have : ∀ k, ∑ c : Fin k → Bool, a k c * ∏ i, π (c i) =
            stopMass F q k false + stopMass F q k true := by
          intro k
          simp only [ha, hπ, add_mul, Finset.sum_add_distrib, aux_cp_Fsum]
        simp only [this]; exact hFterm)
    have hrhs : ∀ k : ℕ, ∑ c : Fin k → Bool, a k c * ∏ i, π (c i) =
        stopMass F q k false + stopMass F q k true := by
      intro k
      simp only [ha, hπ, add_mul, Finset.sum_add_distrib, aux_cp_Fsum]
    simp only [hrhs] at hW
    have hκsum : κ false + κ true = factoryCost G p := by
      simp only [hκ, factoryCost]
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun m => (mul_add _ _ _).symm
    rw [hκsum] at hW
    change _ ≤ ENNReal.ofReal (max Cg 0 * max Cf 0)
    refine hW.trans ?_
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    refine mul_le_mul' (hGcost.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((le_of_eq rfl).trans (hFcost.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
