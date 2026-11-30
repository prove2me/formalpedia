-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.contract_cyclic_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:11:55.240313+00:00
-- url     : https://prove2.me/submissions/940d2acf-edae-4edb-89e6-8c7e0832d4ed

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
open scoped ENNReal

namespace GirthFiltering.RandomFiltering.ContractAux

open GirthFiltering.RandomFiltering

theorem walk_append {L : List ActiveEdge} : ∀ (ts : List (Fin L.length × Bool)) (a b c : ℕ)
    (ts' : List (Fin L.length × Bool)),
    IsListWalk L a ts b → IsListWalk L b ts' c → IsListWalk L a (ts ++ ts') c
  | [], a, b, c, ts', h1, h2 => by
      simp only [IsListWalk] at h1; subst h1; simpa using h2
  | t :: ts, a, b, c, ts', h1, h2 => by
      simp only [IsListWalk, List.cons_append] at h1 ⊢
      exact ⟨h1.1, walk_append ts _ b c ts' h1.2 h2⟩

theorem chain {L : List ActiveEdge} (s : ℕ → ℕ) (W : ℕ → List (Fin L.length × Bool)) :
    ∀ n, (∀ j < n, IsListWalk L (s j) (W j) (s (j+1))) →
      IsListWalk L (s 0) ((List.range n).flatMap W) (s n)
  | 0, _ => by simp [IsListWalk]
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append]
      refine walk_append _ _ (s n) _ _ (chain s W n (fun j hj => h j (by omega))) ?_
      simpa using h n (by omega)

/-- direction choice -/
def dirOf (e : ActiveEdge) (a b : ℕ) : Bool := decide (e.u = a ∧ e.v = b)

theorem dirOf_spec (e : ActiveEdge) (a b : ℕ) (h : e.Joins a b) :
    e.src (dirOf e a b) = a ∧ e.dst (dirOf e a b) = b := by
  unfold dirOf ActiveEdge.src ActiveEdge.dst
  by_cases h1 : e.u = a ∧ e.v = b
  · rw [decide_eq_true h1]; exact ⟨h1.1, h1.2⟩
  · have h2 : e.v = a ∧ e.u = b := h.resolve_left h1
    rw [decide_eq_false h1]; exact ⟨h2.1, h2.2⟩

theorem walk_single {L : List ActiveEdge} (p : Fin L.length) (a b : ℕ)
    (h : (L.get p).Joins a b) : IsListWalk L a [(p, dirOf (L.get p) a b)] b := by
  have := dirOf_spec _ _ _ h
  simp only [IsListWalk]
  exact ⟨this.1, this.2⟩

theorem count_flatMap_zero {α : Type} [DecidableEq α] (x : α) (W : ℕ → List α) :
    ∀ n, (∀ j < n, (W j).count x = 0) → ((List.range n).flatMap W).count x = 0
  | 0, _ => by simp
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.count_append,
        count_flatMap_zero x W n (fun j hj => h j (by omega))]
      simpa using h n (by omega)

theorem count_flatMap_one {α : Type} [DecidableEq α] (x : α) (W : ℕ → List α) (j0 : ℕ) :
    ∀ n, j0 < n → (∀ j < n, j ≠ j0 → (W j).count x = 0) → (W j0).count x = 1 →
      ((List.range n).flatMap W).count x = 1
  | 0, h, _, _ => by omega
  | n + 1, hj0, h, h1 => by
      rw [List.range_succ, List.flatMap_append, List.count_append]
      by_cases hn : j0 = n
      · subst hn
        rw [count_flatMap_zero x W j0 (fun j hj => h j (by omega) (by omega))]
        simpa using h1
      · rw [count_flatMap_one x W j0 n (by omega) (fun j hj hne => h j (by omega) hne) h1]
        simpa using h n (by omega) (Ne.symm hn)

theorem count_filterMap {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → Option β)
    (p0 : α) (q0 : β) (hp : f p0 = some q0) (hinj : ∀ p, f p = some q0 → p = p0) :
    ∀ l : List α, (l.filterMap f).count q0 = l.count p0
  | [] => by simp
  | x :: l => by
      rw [List.count_cons, ← count_filterMap f p0 q0 hp hinj l]
      rcases hfx : f x with _ | q
      · rw [List.filterMap_cons_none hfx]
        have : x ≠ p0 := by rintro rfl; rw [hp] at hfx; cases hfx
        simp [this]
      · rw [List.filterMap_cons_some hfx, List.count_cons]
        by_cases hq : q = q0
        · subst hq; have := hinj x hfx; subst this; simp
        · have : x ≠ p0 := by rintro rfl; rw [hp] at hfx; exact hq (Option.some.inj hfx).symm
          simp [hq, this]

theorem walk_project {L₁ L₂ : List ActiveEdge} (φ : ℕ → ℕ)
    (f : Fin L₁.length → Option (Fin L₂.length))
    (hsome : ∀ p q, f p = some q →
      (L₂.get q).u = φ (L₁.get p).u ∧ (L₂.get q).v = φ (L₁.get p).v) :
    ∀ (ts : List (Fin L₁.length × Bool)) (a b : ℕ), IsListWalk L₁ a ts b →
      (∀ t ∈ ts, f t.1 = none → φ (L₁.get t.1).u = φ (L₁.get t.1).v) →
      IsListWalk L₂ (φ a) (ts.filterMap (fun t => (f t.1).map (fun q => (q, t.2)))) (φ b)
  | [], a, b, h, _ => by simp only [IsListWalk] at h ⊢; rw [h]; simp [IsListWalk]
  | t :: ts, a, b, h, hn => by
      simp only [IsListWalk] at h
      obtain ⟨h1, h2⟩ := h
      have ih := walk_project φ f hsome ts _ b h2 (fun t' ht' => hn t' (List.mem_cons_of_mem _ ht'))
      rcases hft : f t.1 with _ | q
      · rw [List.filterMap_cons_none (by simp [hft])]
        have he := hn t (by simp) hft
        have he' : φ L₁[t.1.val].u = φ L₁[t.1.val].v := by simpa using he
        have : φ a = φ ((L₁.get t.1).dst t.2) := by
          rw [← h1]; unfold ActiveEdge.src ActiveEdge.dst; cases t.2 <;> simp [he']
        rw [this]; exact ih
      · rw [List.filterMap_cons_some (b := (q, t.2)) (by simp [hft])]
        have hs0 := hsome _ _ hft
        have hs : L₂[q.val].u = φ L₁[t.1.val].u ∧ L₂[q.val].v = φ L₁[t.1.val].v := by
          simpa using hs0
        simp only [IsListWalk]
        refine ⟨?_, ?_⟩
        · rw [← h1]; unfold ActiveEdge.src; cases t.2 <;> simp [hs.1, hs.2]
        · have : (L₂.get q).dst t.2 = φ ((L₁.get t.1).dst t.2) := by
            unfold ActiveEdge.dst; cases t.2 <;> simp [hs.1, hs.2]
          rw [this]; exact ih


theorem fst_filterMap {α β γ : Type} (f : α → Option β) :
    ∀ ts : List (α × γ), (ts.filterMap (fun t => (f t.1).map (fun q => (q, t.2)))).map Prod.fst =
      (ts.map Prod.fst).filterMap f
  | [] => rfl
  | t :: ts => by
      rcases hft : f t.1 with _ | q
      · rw [List.filterMap_cons_none (by simp [hft]), List.map_cons,
          List.filterMap_cons_none hft, fst_filterMap f ts]
      · rw [List.filterMap_cons_some (b := (q, t.2)) (by simp [hft]), List.map_cons,
          List.map_cons, List.filterMap_cons_some hft, fst_filterMap f ts]

theorem zwalk (Z P : List ActiveEdge) {x y : ℕ} (h : Relation.ReflTransGen (listAdj Z) x y) :
    ∃ ws : List (Fin (Z ++ P).length × Bool), IsListWalk (Z ++ P) x ws y ∧
      ∀ t ∈ ws, t.1.val < Z.length := by
  induction h with
  | refl => exact ⟨[], rfl, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ws, hw, hws⟩ := ih
    obtain ⟨e, he, hj⟩ := hbc
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    let p : Fin (Z ++ P).length := ⟨i.val, by simp; omega⟩
    have hp : (Z ++ P).get p = Z.get i := by
      simp [p, List.getElem_append_left]
    refine ⟨ws ++ [(p, dirOf ((Z ++ P).get p) b c)], walk_append _ _ b _ _ hw
      (walk_single p b c (by rw [hp]; exact hj)), ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hws t ht
    · simp at ht; rw [ht]; exact i.isLt

theorem cycle_walk {L : List ActiveEdge} (C : ListCycle L) :
    ∃ (ts : List (Fin L.length × Bool)) (a : ℕ), IsListWalk L a ts a ∧
      (∀ t ∈ ts, ∃ j, t.1 = C.edge j) ∧ ∀ j, (ts.map Prod.fst).count (C.edge j) = 1 := by
  have hk := C.positive
  set k := C.length
  let idx : ℕ → Fin k := fun j => ⟨j % k, Nat.mod_lt _ hk⟩
  let s : ℕ → ℕ := fun j => C.vertex (idx j)
  have hnext : ∀ j, (⟨((idx j).val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = idx (j + 1) := by
    intro j; apply Fin.ext; simp [idx, Nat.mod_add_mod]
  have hinc : ∀ j, (L.get (C.edge (idx j))).Joins (s j) (s (j + 1)) := by
    intro j; have := C.incident (idx j); rw [hnext j] at this; exact this
  let W : ℕ → List (Fin L.length × Bool) := fun j =>
    [(C.edge (idx j), dirOf (L.get (C.edge (idx j))) (s j) (s (j + 1)))]
  have hw := chain s W k (fun j _ => walk_single _ _ _ (hinc j))
  have hsk : s k = s 0 := by simp [s, idx]
  rw [hsk] at hw
  refine ⟨_, _, hw, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_flatMap, W, List.mem_singleton] at ht
    obtain ⟨j, -, rfl⟩ := ht
    exact ⟨_, rfl⟩
  · intro j0
    rw [List.map_flatMap]
    apply count_flatMap_one _ _ j0.val k j0.isLt
    · intro j hj hne
      simp only [W, List.map_cons, List.map_nil, List.count_singleton]
      have : C.edge (idx j) ≠ C.edge j0 := by
        intro h; have := C.edges_distinct h
        apply hne; rw [← this]; simp [idx, Nat.mod_eq_of_lt hj]
      simp [this]
    · have : idx j0.val = j0 := by apply Fin.ext; show j0.val % k = j0.val; exact Nat.mod_eq_of_lt j0.isLt
      simp [W, this]

end GirthFiltering.RandomFiltering.ContractAux

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.ContractAux

theorem solution (Z P : List ActiveEdge) (φ : ℕ → ℕ)
    (hZ : ¬ ListCyclic Z)
    (hφ : ∀ x y, φ x = φ y ↔ Relation.ReflTransGen (listAdj Z) x y) :
    ListCyclic (Z ++ P) ↔ ListCyclic (P.map (relabel φ)) := by
  have w2c := listGraph_api.1
  constructor
  · rintro ⟨C⟩
    obtain ⟨ts, a, hw, hmem, hcount⟩ := cycle_walk C
    by_cases hP : ∃ j, Z.length ≤ (C.edge j).val
    · obtain ⟨j0, hj0⟩ := hP
      let f : Fin (Z ++ P).length → Option (Fin (P.map (relabel φ)).length) := fun p =>
        if h : Z.length ≤ p.val then
          some ⟨p.val - Z.length, by have := p.isLt; simp at this ⊢; omega⟩
        else none
      have hsome : ∀ p q, f p = some q →
          ((P.map (relabel φ)).get q).u = φ ((Z ++ P).get p).u ∧
          ((P.map (relabel φ)).get q).v = φ ((Z ++ P).get p).v := by
        intro p q hpq
        simp only [f] at hpq
        split_ifs at hpq with h
        cases hpq
        simp [relabel, List.getElem_append_right h]
      have hnone : ∀ t ∈ ts, f t.1 = none →
          φ ((Z ++ P).get t.1).u = φ ((Z ++ P).get t.1).v := by
        intro t _ hft
        simp only [f] at hft
        split_ifs at hft with h
        push Not at h
        apply (hφ _ _).mpr
        apply Relation.ReflTransGen.single
        refine ⟨Z[t.1.val], List.getElem_mem h, ?_⟩
        left; simp [List.getElem_append_left h]
      have hw' := walk_project φ f hsome ts a a hw hnone
      obtain ⟨q0, hq0⟩ : ∃ q0, f (C.edge j0) = some q0 := ⟨_, dif_pos hj0⟩
      obtain ⟨C', -, -⟩ := w2c _ _ _ q0 hw' (by
        rw [fst_filterMap, count_filterMap f (C.edge j0) q0 hq0 ?_, hcount]
        intro p hp
        simp only [f] at hp hq0
        split_ifs at hp with h
        rw [dif_pos hj0] at hq0
        have := congrArg Fin.val (Option.some.inj (hp.trans hq0.symm))
        simp at this
        exact Fin.ext (by omega))
      exact ⟨C'⟩
    · push Not at hP
      let f : Fin (Z ++ P).length → Option (Fin Z.length) := fun p =>
        if h : p.val < Z.length then some ⟨p.val, h⟩ else none
      have hsome : ∀ p q, f p = some q →
          (Z.get q).u = id ((Z ++ P).get p).u ∧ (Z.get q).v = id ((Z ++ P).get p).v := by
        intro p q hpq
        simp only [f] at hpq
        split_ifs at hpq with h
        cases hpq
        simp [List.getElem_append_left h]
      have hnone : ∀ t ∈ ts, f t.1 = none →
          id ((Z ++ P).get t.1).u = id ((Z ++ P).get t.1).v := by
        intro t ht hft
        obtain ⟨j, hj⟩ := hmem t ht
        simp only [f] at hft
        split_ifs at hft with h
        exact absurd (by rw [hj]; exact hP j) h
      have hw' := walk_project id f hsome ts a a hw hnone
      obtain ⟨q0, hq0⟩ : ∃ q0, f (C.edge ⟨0, C.positive⟩) = some q0 := ⟨_, dif_pos (hP _)⟩
      obtain ⟨C', -, -⟩ := w2c _ _ _ q0 hw' (by
        rw [fst_filterMap, count_filterMap f _ q0 hq0 ?_, hcount]
        intro p hp
        simp only [f] at hp hq0
        split_ifs at hp with h
        rw [dif_pos (hP _)] at hq0
        have := congrArg Fin.val (Option.some.inj (hp.trans hq0.symm))
        simp at this
        exact Fin.ext (by omega))
      exact absurd ⟨C'⟩ hZ
  · rintro ⟨C'⟩
    have hk := C'.positive
    set k := C'.length
    have hlen : (P.map (relabel φ)).length = P.length := by simp
    let nxt : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
    let w : Fin k → ℕ := C'.vertex
    let qq : Fin k → Fin P.length := fun i => ⟨(C'.edge i).val, hlen ▸ (C'.edge i).isLt⟩
    let e : Fin k → ActiveEdge := fun i => P.get (qq i)
    have hrel : ∀ i, (P.map (relabel φ)).get (C'.edge i) = relabel φ (e i) := by
      intro i; simp [e, qq]
    let d : Fin k → Bool := fun i => dirOf ((P.map (relabel φ)).get (C'.edge i)) (w i) (w (nxt i))
    have hds : ∀ i, ((P.map (relabel φ)).get (C'.edge i)).src (d i) = w i ∧
        ((P.map (relabel φ)).get (C'.edge i)).dst (d i) = w (nxt i) :=
      fun i => dirOf_spec _ _ _ (C'.incident i)
    let a : Fin k → ℕ := fun i => (e i).src (d i)
    let b : Fin k → ℕ := fun i => (e i).dst (d i)
    have hsrc : ∀ (x : ActiveEdge) (dd : Bool), (relabel φ x).src dd = φ (x.src dd) := by
      intro x dd; cases dd <;> rfl
    have hdst : ∀ (x : ActiveEdge) (dd : Bool), (relabel φ x).dst dd = φ (x.dst dd) := by
      intro x dd; cases dd <;> rfl
    have hφa : ∀ i, φ (a i) = w i := by
      intro i; rw [← (hds i).1, hrel, hsrc]
    have hφb : ∀ i, φ (b i) = w (nxt i) := by
      intro i; rw [← (hds i).2, hrel, hdst]
    have hz : ∀ i, ∃ ws : List (Fin (Z ++ P).length × Bool),
        IsListWalk (Z ++ P) (b i) ws (a (nxt i)) ∧ ∀ t ∈ ws, t.1.val < Z.length :=
      fun i => zwalk Z P ((hφ _ _).mp (by rw [hφb, hφa]))
    choose zw hzw1 hzw2 using hz
    let pos : Fin k → Fin (Z ++ P).length := fun i =>
      ⟨Z.length + (qq i).val, by have := (qq i).isLt; simp only [List.length_append]; omega⟩
    have hpos : ∀ i, (Z ++ P).get (pos i) = e i := by
      intro i; simp [pos, e, List.getElem_append_right]
    let idx : ℕ → Fin k := fun j => ⟨j % k, Nat.mod_lt _ hk⟩
    have hnext : ∀ j, nxt (idx j) = idx (j + 1) := by
      intro j; apply Fin.ext; simp [nxt, idx, Nat.mod_add_mod]
    let s : ℕ → ℕ := fun j => a (idx j)
    let W : ℕ → List (Fin (Z ++ P).length × Bool) := fun j =>
      (pos (idx j), d (idx j)) :: zw (idx j)
    have hW : ∀ j < k, IsListWalk (Z ++ P) (s j) (W j) (s (j + 1)) := by
      intro j _
      simp only [W, s, IsListWalk]
      refine ⟨by rw [hpos], ?_⟩
      rw [hpos, ← hnext]
      exact hzw1 (idx j)
    have hw := chain s W k hW
    have hsk : s k = s 0 := by simp [s, idx]
    rw [hsk] at hw
    have hzero : ∀ j, ((zw (idx j)).map Prod.fst).count (pos (idx 0)) = 0 := by
      intro j
      apply List.count_eq_zero.mpr
      intro hm
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
      have := hzw2 _ t ht
      rw [hteq] at this
      simp [pos] at this
    obtain ⟨C, -, -⟩ := w2c _ _ _ (pos (idx 0)) hw (by
      rw [List.map_flatMap]
      apply count_flatMap_one _ _ 0 k hk
      · intro j hj hne
        simp only [W, List.map_cons, List.count_cons, hzero]
        have h1 : pos (idx j) ≠ pos (idx 0) := by
          intro h
          have h2 := congrArg Fin.val h
          simp [pos, qq] at h2
          have h3 := C'.edges_distinct (Fin.ext h2)
          have h4 := congrArg Fin.val h3
          simp [idx, Nat.mod_eq_of_lt hj] at h4
          exact hne h4
        simp [h1]
      · simp only [W, List.map_cons, List.count_cons, hzero]
        simp)
    exact ⟨C⟩
