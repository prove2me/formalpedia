-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.process_elementary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:47.429242+00:00
-- url     : https://prove2.me/submissions/239a1163-2d74-43a5-b93b-062a6b4bb497

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

open EnumeratingComplexity224.Dichotomy

namespace EC224A

theorem mem_words (t : ℕ) (u : Word) : u ∈ words t ↔ u.length = t := by
  induction t generalizing u with
  | zero => simp [words]
  | succ t ih =>
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, h | h⟩ <;> subst h <;> simp [(ih v).1 hv]
    · intro h
      have hne : u ≠ [] := by rintro rfl; simp at h
      refine ⟨u.dropLast, (ih _).2 (by simp [h]), ?_⟩
      have := (List.dropLast_append_getLast hne).symm
      cases hb : u.getLast hne
      · left; rw [hb] at this; exact this
      · right; rw [hb] at this; exact this

theorem lookup_map (u : Word) (g : Word × SlowState → SlowState) :
    ∀ b : Table, lookup u (b.map (fun row => (row.1, g row))) =
      if u ∈ b.map Prod.fst then g (u, lookup u b) else lookup u b
  | [] => by simp [lookup]
  | (v, s) :: rest => by
    by_cases h : u = v
    · subst h; simp [lookup]
    · have := lookup_map u g rest
      simp only [List.map_cons, lookup, h, if_false, List.mem_cons, false_or]
      exact this

theorem lookup_mapWords (u : Word) (f : Word → SlowState) :
    ∀ L : List Word, lookup u (L.map (fun v => (v, f v))) =
      if u ∈ L then f u else ((∅ : Finset ℕ), false, false, false)
  | [] => by simp [lookup]
  | v :: rest => by
    by_cases h : u = v
    · subst h; simp [lookup]
    · have := lookup_mapWords u f rest
      simp only [List.map_cons, lookup, h, if_false, List.mem_cons, false_or]
      exact this

theorem keys_collectOnce (p : Machine) (k t : ℕ) (b : Table) :
    (collectOnce p k t b).map Prod.fst = b.map Prod.fst := by
  unfold collectOnce
  split <;> simp

theorem keys_collectLoop (p : Machine) (k t : ℕ) :
    ∀ (n : ℕ) (b : Table), (collectLoop p k t n b).map Prod.fst = b.map Prod.fst
  | 0, b => rfl
  | n + 1, b => by
    simp only [collectLoop]
    rw [keys_collectLoop p k t n, keys_collectOnce]

theorem keys_mapWords (f : Word → SlowState) :
    ∀ L : List Word, (L.map (fun v => (v, f v))).map Prod.fst = L
  | [] => rfl
  | v :: L => by simp only [List.map_cons]; rw [keys_mapWords f L]

theorem keys_scatter (m p : Machine) (l t : ℕ) (old : Table) :
    (scatterTable m p l t old).map Prod.fst = words t := by
  unfold scatterTable
  exact keys_mapWords _ _

theorem keys_history (m p : Machine) (k l : ℕ) :
    ∀ t, (history m p k l t).map Prod.fst = words t
  | 0 => rfl
  | t + 1 => by
    simp only [history]
    rw [keys_collectLoop, keys_scatter]


theorem lookup_collectOnce (p : Machine) (k t : ℕ) (b : Table) (u : Word) :
    lookup u (collectOnce p k t b) = lookup u b ∨
      ∃ F, eligible p t F (u, lookup u b) = true ∧
        lookup u (collectOnce p k t b) = (F, true, released (lookup u b), true) := by
  unfold collectOnce
  split
  · left; rfl
  · rename_i F _
    rw [lookup_map u (fun row => if eligible p t F row = true then
        (F, true, released row.2, true) else row.2) b]
    split_ifs with h1 h2
    · right; exact ⟨F, h2, rfl⟩
    · left; rfl
    · left; rfl

def Rel (p : Machine) (t : ℕ) (u : Word) (s0 s' : SlowState) : Prop :=
  s' = s0 ∨
    (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
      frozen s0 = false ∧ position s0 ⊆ position s' ∧
      position s' ⊆ fastPosition p t u)

theorem rel_collectOnce (p : Machine) (k t : ℕ) (b : Table) (u : Word) (s0 : SlowState)
    (h : Rel p t u s0 (lookup u b)) : Rel p t u s0 (lookup u (collectOnce p k t b)) := by
  rcases lookup_collectOnce p k t b u with h1 | ⟨F, hel, h1⟩
  · rw [h1]; exact h
  · rw [h1]
    simp only [eligible, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at hel
    obtain ⟨hfr, hsub, hF⟩ := hel
    rcases h with h | ⟨_, hfr', _⟩
    · right
      rw [h] at hfr hsub ⊢
      exact ⟨rfl, rfl, rfl, hfr, hsub, hF⟩
    · rw [hfr'] at hfr; exact absurd hfr (by decide)

theorem rel_collectLoop (p : Machine) (k t : ℕ) (u : Word) (s0 : SlowState) :
    ∀ (n : ℕ) (b : Table), Rel p t u s0 (lookup u b) →
      Rel p t u s0 (lookup u (collectLoop p k t n b))
  | 0, b, h => h
  | n + 1, b, h => by
    simp only [collectLoop]
    exact rel_collectLoop p k t u s0 n _ (rel_collectOnce p k t b u s0 h)

theorem tapePrefix_length (w : Tape) (t : ℕ) : (tapePrefix w t).length = t := by
  simp [tapePrefix]

theorem tapePrefix_take (w : Tape) (t : ℕ) : (tapePrefix w (t + 1)).take t = tapePrefix w t := by
  simp [tapePrefix, List.range_succ]

theorem lookup_scatter (m p : Machine) (l t : ℕ) (old : Table) (u : Word)
    (hu : u.length = t) :
    lookup u (scatterTable m p l t old) =
      (let s := lookup (u.take (t - 1)) old
       let hit := frozen s && (catPositions m l t).contains (position s)
       if hit then (fastPosition p t u, false, true, false)
         else (position s, frozen s, false, false)) := by
  unfold scatterTable
  rw [lookup_mapWords]
  rw [if_pos ((mem_words t u).2 hu)]

theorem stage_step (m p : Machine) (k l : ℕ) (w : Tape) :
    slowState m p k l 0 w = ((∅ : Finset ℕ), false, false, false) ∧
    ∀ t : ℕ,
      let s := slowState m p k l t w
      let s' := slowState m p k l (t + 1) w
      let s0 : SlowState :=
        if (frozen s && (catPositions m l (t + 1)).contains (position s)) = true then
          (fastPosition p (t + 1) (tapePrefix w (t + 1)), false, true, false)
        else (position s, frozen s, false, false)
      s' = s0 ∨
        (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
          frozen s0 = false ∧ position s0 ⊆ position s' ∧
          position s' ⊆ fastPosition p (t + 1) (tapePrefix w (t + 1))) := by
  refine ⟨?_, ?_⟩
  · simp [slowState, history, tapePrefix, lookup]
  · intro t
    intro s s' s0
    have hs' : s' = lookup (tapePrefix w (t + 1))
        (collectLoop p k (t + 1) (2 ^ (k + 2))
          (scatterTable m p l (t + 1) (history m p k l t))) := rfl
    have hsc : lookup (tapePrefix w (t + 1)) (scatterTable m p l (t + 1) (history m p k l t))
        = s0 := by
      rw [lookup_scatter m p l (t + 1) _ _ (tapePrefix_length w _)]
      simp only [Nat.add_sub_cancel, tapePrefix_take]
      rfl
    have := rel_collectLoop p k (t + 1) (tapePrefix w (t + 1)) s0 (2 ^ (k + 2))
      (scatterTable m p l (t + 1) (history m p k l t)) (by rw [hsc]; left; rfl)
    rw [← hs'] at this
    exact this

theorem frozen_succ (m p : Machine) (k l : ℕ) (w : Tape) (t : ℕ)
    (hr : released (slowState m p k l (t + 1) w) = false)
    (hf : frozen (slowState m p k l t w) = true) :
    frozen (slowState m p k l (t + 1) w) = true := by
  have h := (stage_step m p k l w).2 t
  simp only at h
  split_ifs at h with hit
  · rcases h with h | ⟨_, _, h2, _⟩
    · rw [h] at hr; simp [released] at hr
    · rw [h2] at hr; simp [released] at hr
  · rcases h with h | ⟨_, h1, _⟩
    · rw [h]; simpa [frozen] using hf
    · exact h1

theorem collected_frozen (m p : Machine) (k l : ℕ) (w : Tape) (t : ℕ)
    (hc : collected (slowState m p k l t w) = true) :
    frozen (slowState m p k l t w) = true := by
  cases t with
  | zero => rw [(stage_step m p k l w).1] at hc; simp [collected] at hc
  | succ t =>
    have h := (stage_step m p k l w).2 t
    simp only at h
    rcases h with h | ⟨_, h1, _⟩
    · rw [h] at hc; split_ifs at hc <;> simp [collected] at hc
    · exact h1

theorem case_trichotomy (m p : Machine) (k l : ℕ) (w : Tape) :
    caseA m p k l w ∨ caseB m p k l w ∨ caseC m p k l w := by
  by_cases hA : caseA m p k l w
  · exact Or.inl hA
  right
  unfold caseA at hA
  push Not at hA
  obtain ⟨T, hT⟩ := hA
  have hT' : ∀ t ≥ T, released (slowState m p k l t w) = false := by
    intro t ht
    have := hT t ht
    simpa using this
  by_cases hB : ∃ t1 ≥ T, frozen (slowState m p k l t1 w) = true
  · left
    obtain ⟨t1, ht1, hf1⟩ := hB
    refine ⟨t1, fun t ht => ⟨?_, hT' t (le_trans ht1 ht)⟩⟩
    induction t, ht using Nat.le_induction with
    | base => exact hf1
    | succ n hn ih => exact frozen_succ m p k l w n (hT' _ (by omega)) ih
  · right
    push Not at hB
    refine ⟨T, fun t ht => ⟨?_, hT' t ht, ?_⟩⟩
    · simpa using hB t ht
    · by_contra hc
      have := collected_frozen m p k l w t (by simpa using hc)
      have h2 := hB t ht
      simp_all

theorem step_props (m : Machine) (p y : Word) (w : Tape) (s : Configuration) :
    (machineStep m p y w s).head ≤ s.head + 1 ∧
    s.printed ⊆ (machineStep m p y w s).printed := by
  unfold machineStep
  split
  · simp
  · dsimp only
    split <;> simp

theorem step_congr (m : Machine) (p y : Word) (v w : Tape) (s : Configuration)
    (h : v s.head = w s.head) :
    machineStep m p y v s = machineStep m p y w s := by
  unfold machineStep
  split
  · rfl
  · dsimp only
    split <;> simp [h]

theorem run_congr (m : Machine) (p y : Word) (v w : Tape) :
    ∀ t : ℕ, (∀ i < t, v i = w i) →
      machineRun m p y v t = machineRun m p y w t ∧ (machineRun m p y w t).head ≤ t
  | 0, _ => ⟨rfl, by simp [machineRun]; rfl⟩
  | t + 1, h => by
    obtain ⟨h1, h2⟩ := run_congr m p y v w t (fun i hi => h i (by omega))
    simp only [machineRun]
    rw [h1]
    refine ⟨step_congr m p y v w _ (h _ (by omega)), ?_⟩
    have := (step_props m p y w (machineRun m p y w t)).1
    omega

theorem stageOutput_congr' (m : Machine) (p y : Word) (v w : Tape) (t : ℕ)
    (h : ∀ i < t, v i = w i) :
    stageOutput m p y v t = stageOutput m p y w t := by
  unfold stageOutput
  rw [(run_congr m p y v w t h).1]

theorem stageOutput_mono (m : Machine) (p y : Word) (w : Tape) :
    Monotone (fun t => stageOutput m p y w t) := by
  apply monotone_nat_of_le_succ
  intro t
  exact (step_props m p y w (machineRun m p y w t)).2

theorem fast_eq (p : Machine) (w : Tape) (t : ℕ) :
    fastPosition p t (tapePrefix w t) = stageOutput p [] [] w t := by
  unfold fastPosition
  apply stageOutput_congr'
  intro i hi
  simp [extend, tapePrefix, hi]

theorem pos_sub_s0 (m p : Machine) (k l : ℕ) (w : Tape) (t : ℕ)
    (ih : position (slowState m p k l t w) ⊆ stageOutput p [] [] w t) :
    let s := slowState m p k l t w
    let s0 : SlowState :=
        if (frozen s && (catPositions m l (t + 1)).contains (position s)) = true then
          (fastPosition p (t + 1) (tapePrefix w (t + 1)), false, true, false)
        else (position s, frozen s, false, false)
    position s ⊆ position s0 ∧ position s0 ⊆ stageOutput p [] [] w (t + 1) := by
  intro s s0
  have hmono := stageOutput_mono p [] [] w (Nat.le_succ t)
  simp only [s0]
  split_ifs
  · simp only [position, fast_eq]
    exact ⟨ih.trans hmono, le_rfl⟩
  · exact ⟨le_rfl, ih.trans hmono⟩

theorem pp12 (m p : Machine) (k l : ℕ) (w : Tape) :
    ∀ t, position (slowState m p k l t w) ⊆ stageOutput p [] [] w t ∧
      position (slowState m p k l t w) ⊆ position (slowState m p k l (t + 1) w)
  | t => by
    have h1 : ∀ t, position (slowState m p k l t w) ⊆ stageOutput p [] [] w t := by
      intro t
      induction t with
      | zero => rw [(stage_step m p k l w).1]; simp [position]
      | succ t ih =>
        have hs := (stage_step m p k l w).2 t
        have hp := pos_sub_s0 m p k l w t ih
        simp only at hs hp
        rcases hs with hs | ⟨_, _, _, _, _, h6⟩
        · rw [hs]; exact hp.2
        · rw [fast_eq] at h6; exact h6
    refine ⟨h1 t, ?_⟩
    have hs := (stage_step m p k l w).2 t
    have hp := pos_sub_s0 m p k l w t (h1 t)
    simp only at hs hp
    rcases hs with hs | ⟨_, _, _, _, h5, _⟩
    · rw [hs]; exact hp.1
    · exact hp.1.trans h5

theorem mem_words_nodup : ∀ t, (words t).Nodup ∧ (words t).length = 2 ^ t
  | 0 => by simp [words]
  | t + 1 => by
    obtain ⟨h1, h2⟩ := mem_words_nodup t
    refine ⟨?_, ?_⟩
    · simp only [words]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => by simp, h1.pairwise_of_forall_ne ?_⟩
      intro a _ b _ hab
      simp [Function.onFun]
      exact Ne.symm hab
    · simp only [words, List.length_flatMap, List.length_cons, List.length_nil]
      rw [List.map_const', List.sum_replicate, h2]; simp [pow_succ, mul_comm]

theorem table_eq (b : Table) (h : (b.map Prod.fst).Nodup) :
    b = (b.map Prod.fst).map (fun u => (u, lookup u b)) := by
  induction b with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨v, s⟩ := r
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    have hl : lookup v ((v, s) :: rest) = s := by simp [lookup]
    rw [hl]
    congr 1
    conv_lhs => rw [ih h.2]
    apply List.map_congr_left
    intro u hu
    have : u ≠ v := fun e => h.1 (e ▸ hu)
    simp [lookup, this]

theorem cyl_eq (u : Word) :
    {w : Tape | tapePrefix w u.length = u} =
      Set.pi (↑(Finset.range u.length)) (fun i => {u.getD i false}) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · rintro h i hi
    rw [← h]; simp [tapePrefix, hi]
  · intro h
    apply List.ext_getElem (by simp [tapePrefix])
    intro i h1 h2
    simp only [tapePrefix, List.getElem_map, List.getElem_range]
    rw [h i h2]; simp [List.getD, h2]

instance fairBit_prob : MeasureTheory.IsProbabilityMeasure fairBit := by
  unfold fairBit; infer_instance

theorem fairBit_singleton (b : Bool) : fairBit {b} = 2⁻¹ := by
  unfold fairBit
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  simp

theorem cyl_measure (u : Word) :
    tapeMeasure {w : Tape | tapePrefix w u.length = u} = (2⁻¹ : ENNReal) ^ u.length := by
  rw [cyl_eq]
  unfold tapeMeasure
  rw [MeasureTheory.Measure.infinitePi_pi]
  · simp [fairBit_singleton]
  · intro i _; exact measurableSet_singleton _

theorem cyl_meas (u : Word) : MeasurableSet {w : Tape | tapePrefix w u.length = u} := by
  rw [cyl_eq]
  exact MeasurableSet.pi (Set.to_countable _) (fun i _ => measurableSet_singleton _)

theorem union_measure (t : ℕ) (A : Finset Word) (hA : ∀ u ∈ A, u.length = t) :
    tapeMeasure {w : Tape | tapePrefix w t ∈ A} = A.card * (2⁻¹ : ENNReal) ^ t := by
  have hset : {w : Tape | tapePrefix w t ∈ A} = ⋃ u ∈ A, {w : Tape | tapePrefix w u.length = u} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h; exact ⟨_, h, by rw [hA _ h]⟩
    · rintro ⟨u, hu, h⟩; rw [hA u hu] at h; rw [h]; exact hu
  rw [hset, MeasureTheory.measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun u hu => by rw [cyl_measure, hA u hu])]
    simp
  · intro u _ v hv huv
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [hA u ‹_›] at h1; rw [hA v hv] at h2
    exact huv (h1.symm.trans h2)
  · intro u _; exact cyl_meas u

theorem count_measure (t : ℕ) (b : Table) (hb : b.map Prod.fst = words t)
    (P : Word × SlowState → Bool) :
    tapeMeasure {w | P (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
      ENNReal.ofReal (((b.filter P).length : ℝ) / (2 : ℝ) ^ t) := by
  have hnd := (mem_words_nodup t).1
  have hbe := table_eq b (hb ▸ hnd)
  rw [hb] at hbe
  set A := ((words t).filter (fun u => P (u, lookup u b))).toFinset with hAdef
  have hset : {w | P (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
      {w : Tape | tapePrefix w t ∈ A} := by
    ext w
    simp [hAdef, mem_words, tapePrefix_length]
  have hcard : (b.filter P).length = A.card := by
    rw [hAdef, List.toFinset_card_of_nodup (hnd.filter _)]
    conv_lhs => rw [hbe]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hset, union_measure t A (by intro u hu; simp [hAdef, mem_words] at hu; exact hu.1), hcard]
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow, ENNReal.inv_pow, div_eq_mul_inv]

theorem free_after (p : Machine) (t : ℕ) (F : Finset ℕ) (b : Table) :
    (b.map (fun row => (row.1, if eligible p t F row = true then
        ((F, true, released row.2, true) : SlowState) else row.2))).countP
        (fun r => !frozen r.2) + (b.filter (eligible p t F)).length =
      b.countP (fun r => !frozen r.2) := by
  rw [← List.countP_eq_length_filter]
  induction b with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons, List.countP_cons]
    have hpt : (if (!frozen ((r.1, if eligible p t F r = true then
        ((F, true, released r.2, true) : SlowState) else r.2) : Word × SlowState).2) = true
        then 1 else 0) + (if eligible p t F r = true then 1 else 0) =
        if (!frozen r.2) = true then 1 else 0 := by
      by_cases he : eligible p t F r = true
      · have hf : frozen r.2 = false := by
          unfold eligible at he
          cases hfr : frozen r.2 <;> simp_all
        simp only [frozen] at hf
        simp [he, hf, frozen]
      · simp [he]
    omega

theorem foldl_union : ∀ (L : List (Finset ℕ)) (A : Finset ℕ) (x : ℕ),
    x ∈ L.foldl (· ∪ ·) A ↔ x ∈ A ∨ ∃ B ∈ L, x ∈ B
  | [], A, x => by simp
  | B :: L, A, x => by
    simp only [List.foldl_cons]
    rw [foldl_union L (A ∪ B) x]
    simp only [Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨C, hC, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨B, Or.inl rfl, h⟩
      · exact Or.inr ⟨C, Or.inr hC, h⟩
    · rintro (h | ⟨C, (rfl | hC), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨C, hC, h⟩

theorem decode_code (G : Finset ℕ) :
    (Finset.range (finiteSetCode G + 1)).filter
      (fun i => (finiteSetCode G).testBit i = true) = G := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have key : (finiteSetCode G).testBit i = true ↔ i ∈ G := by
    unfold finiteSetCode
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  rw [key]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : 2 ^ i ≤ finiteSetCode G :=
      Finset.single_le_sum (f := fun n => 2 ^ n) (fun _ _ => Nat.zero_le _) h
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    omega

theorem collectable_pos (p : Machine) (k t : ℕ) (F : Finset ℕ) (b : Table)
    (h : collectable p k t F b = true) : 2 ^ t ≤ 2 ^ (k + 2) * batchCount p t F b := by
  simpa [collectable] using h

theorem mem_candidates (p : Machine) (k t : ℕ) (F : Finset ℕ) (b : Table)
    (hb : b.map Prod.fst = words t) (h : collectable p k t F b = true) :
    F ∈ candidates p t := by
  have h1 := collectable_pos p k t F b h
  have hpos : 0 < batchCount p t F b := by
    rcases Nat.eq_zero_or_pos (batchCount p t F b) with h0 | h0
    · rw [h0] at h1; have := Nat.one_le_two_pow (n := t); omega
    · exact h0
  unfold batchCount at hpos
  obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter] at hr
  obtain ⟨hrb, hre⟩ := hr
  have hFsub : F ⊆ fastPosition p t r.1 := by
    unfold eligible at hre
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hre
    exact hre.2.2
  have hrk : r.1 ∈ words t := by rw [← hb]; exact List.mem_map_of_mem hrb
  unfold candidates
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_powerset]
  refine ⟨finiteSetCode F, ⟨F, ?_, rfl⟩, decode_code F⟩
  intro x hx
  rw [foldl_union]
  exact Or.inr ⟨_, List.mem_map_of_mem hrk, hFsub hx⟩

theorem loop_fix (p : Machine) (k t : ℕ) (b : Table) (h : collectOnce p k t b = b) :
    ∀ j, collectLoop p k t j b = b
  | 0 => rfl
  | j + 1 => by simp only [collectLoop]; rw [h]; exact loop_fix p k t b h j

theorem loop_inv (p : Machine) (k t : ℕ) : ∀ (n : ℕ) (b : Table), b.map Prod.fst = words t →
    (∀ F, collectable p k t F (collectLoop p k t n b) = false) ∨
      2 ^ t * n + 2 ^ (k + 2) * (collectLoop p k t n b).countP (fun r => !frozen r.2) ≤
        2 ^ (k + 2) * b.countP (fun r => !frozen r.2)
  | 0, b, _ => Or.inr (by simp [collectLoop])
  | n + 1, b, hb => by
    simp only [collectLoop]
    cases hF : (candidates p t).find? (fun F => collectable p k t F b) with
    | none =>
      have hfix : collectOnce p k t b = b := by unfold collectOnce; rw [hF]
      left
      rw [hfix, loop_fix p k t b hfix]
      intro F
      by_contra hc
      have hm := mem_candidates p k t F b hb (by simpa using hc)
      rw [List.find?_eq_none] at hF
      exact hF F hm (by simpa using hc)
    | some F =>
      have hcol : collectable p k t F b = true := by simpa using List.find?_some hF
      have hb1 : collectOnce p k t b = b.map (fun row => (row.1, if eligible p t F row = true then
          ((F, true, released row.2, true) : SlowState) else row.2)) := by
        unfold collectOnce; rw [hF]
      rcases loop_inv p k t n (collectOnce p k t b) (by rw [keys_collectOnce, hb]) with h | h
      · exact Or.inl h
      · right
        have hfa := free_after p t F b
        have hcp := collectable_pos p k t F b hcol
        unfold batchCount at hcp
        rw [hb1] at h
        rw [← hb1] at hfa h
        set A := 2 ^ (k + 2)
        set f0 := b.countP (fun r => !frozen r.2)
        set f1 := (collectOnce p k t b).countP (fun r => !frozen r.2)
        set c := (b.filter (eligible p t F)).length
        rw [← hfa, mul_add]
        nlinarith

theorem batch_le_free (p : Machine) (t : ℕ) (F : Finset ℕ) (b : Table) :
    (b.filter (eligible p t F)).length ≤ b.countP (fun r => !frozen r.2) := by
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro r _ h
  unfold eligible at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem pp9 (m p : Machine) (k l t : ℕ) (F : Finset ℕ) (ht : 1 ≤ t) :
    collectable p k t F (history m p k l t) = false := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [history]
  set b0 := scatterTable m p l (t + 1) (history m p k l t)
  have hb0 : b0.map Prod.fst = words (t + 1) := keys_scatter _ _ _ _ _
  rcases loop_inv p k (t + 1) (2 ^ (k + 2)) b0 hb0 with h | h
  · exact h F
  · have hlen : b0.countP (fun r => !frozen r.2) ≤ 2 ^ (t + 1) := by
      have := List.countP_le_length (p := fun r : Word × SlowState => !frozen r.2) (l := b0)
      have hl : b0.length = 2 ^ (t + 1) := by
        rw [← List.length_map (f := Prod.fst), hb0, (mem_words_nodup _).2]
      omega
    set bE := collectLoop p k (t + 1) (2 ^ (k + 2)) b0
    have hfree : bE.countP (fun r => !frozen r.2) = 0 := by
      set A := 2 ^ (k + 2)
      set T := 2 ^ (t + 1)
      have hA : 0 < A := by positivity
      have h2 : A * b0.countP (fun r => !frozen r.2) ≤ A * T := Nat.mul_le_mul_left _ hlen
      by_contra hne
      have : A ≤ A * bE.countP (fun r => !frozen r.2) := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hbatch := batch_le_free p (t + 1) F bE
    rw [hfree] at hbatch
    have hb : batchCount p (t + 1) F bE = 0 := by unfold batchCount; omega
    unfold collectable
    rw [hb]
    simp

theorem process_elementary (m p : Machine) :
    (∀ (k l t : ℕ) (w : Tape),
      position (slowState m p k l t w) ⊆ stageOutput p [] [] w t) ∧
    (∀ (k l : ℕ) (w : Tape), Monotone (fun t => position (slowState m p k l t w))) ∧
    (∀ (k l t j : ℕ) (F : Finset ℕ), 1 ≤ t →
      let b := collectLoop p k t j (scatterTable m p l t (history m p k l (t - 1)))
      tapeMeasure {w | eligible p t F (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
        ENNReal.ofReal ((batchCount p t F b : ℝ) / (2 : ℝ) ^ t)) ∧
    (∀ (k l t : ℕ) (F : Finset ℕ), 1 ≤ t →
      collectable p k t F (history m p k l t) = false) := by
  refine ⟨fun k l t w => (pp12 m p k l w t).1, fun k l w =>
    monotone_nat_of_le_succ (fun t => (pp12 m p k l w t).2), ?_, fun k l t F ht => pp9 m p k l t F ht⟩
  intro k l t j F _ b
  have hb : b.map Prod.fst = words t := by
    simp only [b]; rw [keys_collectLoop, keys_scatter]
  exact count_measure t b hb (eligible p t F)

end EC224A

theorem solution (m p : Machine) :
    (∀ (k l t : ℕ) (w : Tape),
      position (slowState m p k l t w) ⊆ stageOutput p [] [] w t) ∧
    (∀ (k l : ℕ) (w : Tape), Monotone (fun t => position (slowState m p k l t w))) ∧
    (∀ (k l t j : ℕ) (F : Finset ℕ), 1 ≤ t →
      let b := collectLoop p k t j (scatterTable m p l t (history m p k l (t - 1)))
      tapeMeasure {w | eligible p t F (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
        ENNReal.ofReal ((batchCount p t F b : ℝ) / (2 : ℝ) ^ t)) ∧
    (∀ (k l t : ℕ) (F : Finset ℕ), 1 ≤ t →
      collectable p k t F (history m p k l t) = false) := EC224A.process_elementary m p
