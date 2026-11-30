-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.listGraph_api
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:34.338907+00:00
-- url     : https://prove2.me/submissions/4ea5e895-3079-48c7-9c97-2c0ab6617dae

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering.ApiAux
open GirthFiltering.RandomFiltering

def PosMap {α : Type} (l₁ l₂ : List α) (e : ℕ → ℕ) : Prop :=
  (∀ i < l₁.length, l₂[e i]? = l₁[i]?) ∧
    ∀ i j, i < l₁.length → j < l₁.length → e i = e j → i = j

theorem lt_of_getElem?_eq {α : Type} {l l' : List α} {k i : ℕ} (h : l[k]? = l'[i]?)
    (hi : i < l'.length) : k < l.length := by
  by_contra hk
  push Not at hk
  rw [List.getElem?_eq_none hk] at h
  simp [hi] at h

theorem PosMap.comp {α : Type} {l₁ l₂ l₃ : List α} {e₁ e₂ : ℕ → ℕ}
    (h₁ : PosMap l₁ l₂ e₁) (h₂ : PosMap l₂ l₃ e₂) : PosMap l₁ l₃ (fun i => e₂ (e₁ i)) := by
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · have h1 := h₁.1 i hi
    rw [h₂.1 _ (lt_of_getElem?_eq h1 hi), h1]
  · exact h₁.2 i j hi hj (h₂.2 _ _ (lt_of_getElem?_eq (h₁.1 i hi) hi)
      (lt_of_getElem?_eq (h₁.1 j hj) hj) hij)

theorem perm_pos {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) : ∃ e, PosMap l₁ l₂ e := by
  induction h with
  | nil => exact ⟨id, by simp, by simp⟩
  | cons x _ ih =>
    obtain ⟨e, he, hi⟩ := ih
    refine ⟨fun i => if i = 0 then 0 else e (i-1) + 1, ?_, ?_⟩
    · intro i hi'
      rcases i with _ | i
      · simp
      · simp only [List.length_cons] at hi'
        simpa using he i (by omega)
    · intro i j hi' hj' hij
      simp only [List.length_cons] at hi' hj'
      rcases i with _ | i <;> rcases j with _ | j <;> simp at hij ⊢
      exact hi i j (by omega) (by omega) hij
  | swap x y l =>
    refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, ?_, ?_⟩
    · intro i hi'
      rcases i with _ | _ | i <;> simp
    · intro i j _ _ hij
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hij ⊢ <;> omega
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁
    obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨_, h₁.comp h₂⟩

theorem sub_pos {α : Type} {l₁ l₂ : List α} (h : l₁.Sublist l₂) : ∃ e, PosMap l₁ l₂ e := by
  induction h with
  | slnil => exact ⟨id, by simp, by simp⟩
  | cons a _ ih =>
    obtain ⟨e, he, hi⟩ := ih
    refine ⟨fun i => e i + 1, fun i hi' => by simpa using he i hi', ?_⟩
    intro i j hi' hj' hij
    exact hi i j hi' hj' (by simpa using hij)
  | cons_cons a _ ih =>
    obtain ⟨e, he, hi⟩ := ih
    refine ⟨fun i => if i = 0 then 0 else e (i-1) + 1, ?_, ?_⟩
    · intro i hi'
      rcases i with _ | i
      · simp
      · simp only [List.length_cons] at hi'
        simpa using he i (by omega)
    · intro i j hi' hj' hij
      simp only [List.length_cons] at hi' hj'
      rcases i with _ | i <;> rcases j with _ | j <;> simp at hij ⊢
      exact hi i j (by omega) (by omega) hij

theorem subperm_pos {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂) : ∃ e, PosMap l₁ l₂ e := by
  obtain ⟨l, hp, hs⟩ := h
  obtain ⟨e₁, h₁⟩ := perm_pos hp.symm
  obtain ⟨e₂, h₂⟩ := sub_pos hs
  exact ⟨_, h₁.comp h₂⟩

/-! Walks -/

def walkVerts (L : List ActiveEdge) : ℕ → List (Fin L.length × Bool) → List ℕ
  | a, [] => [a]
  | a, t :: ts => a :: walkVerts L ((L.get t.1).dst t.2) ts

theorem walk_append (L : List ActiveEdge) (xs ys : List (Fin L.length × Bool)) :
    ∀ a b, IsListWalk L a (xs ++ ys) b ↔ ∃ c, IsListWalk L a xs c ∧ IsListWalk L c ys b := by
  induction xs with
  | nil => intro a b; simp [IsListWalk]
  | cons t xs ih =>
    intro a b
    simp only [List.cons_append, IsListWalk, ih]
    constructor
    · rintro ⟨h1, c, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩
    · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨h1, c, h2, h3⟩

theorem walk_mem_verts (L : List ActiveEdge) :
    ∀ (ts : List (Fin L.length × Bool)) a b, IsListWalk L a ts b → ∀ p ∈ ts,
      (L.get p.1).src p.2 ∈ walkVerts L a ts ∧ (L.get p.1).dst p.2 ∈ walkVerts L a ts := by
  intro ts
  induction ts with
  | nil => intro a b _ p hp; simp at hp
  | cons t ts ih =>
    intro a b hw p hp
    obtain ⟨h1, h2⟩ := hw
    simp only [walkVerts, List.mem_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨Or.inl h1, Or.inr ?_⟩
      cases ts with
      | nil => simp [walkVerts]
      | cons _ _ => simp [walkVerts]
    · obtain ⟨h3, h4⟩ := ih _ _ h2 p hp
      exact ⟨Or.inr h3, Or.inr h4⟩

theorem walk_suffix (L : List ActiveEdge) :
    ∀ (ps : List (Fin L.length × Bool)) z x y, IsListWalk L z ps x → y ∈ walkVerts L z ps →
      ∃ A B, ps = A ++ B ∧ IsListWalk L y B x ∧ (walkVerts L y B).Sublist (walkVerts L z ps) := by
  intro ps
  induction ps with
  | nil =>
    intro z x y hw hy
    simp [walkVerts] at hy
    subst hy
    exact ⟨[], [], rfl, hw, List.Sublist.refl _⟩
  | cons t ps ih =>
    intro z x y hw hy
    simp only [walkVerts, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨[], t :: ps, rfl, hw, List.Sublist.refl _⟩
    · obtain ⟨A, B, hAB, hB, hsub⟩ := ih _ x y hw.2 hy
      refine ⟨t :: A, B, by simp [hAB], hB, ?_⟩
      simp only [walkVerts]
      exact hsub.cons _

theorem src_mem_ends (r : ActiveEdge) (d d' : Bool) :
    r.src d = r.src d' ∨ r.src d = r.dst d' := by
  cases d <;> cases d' <;> simp [ActiveEdge.src, ActiveEdge.dst]

theorem simple_path (L : List ActiveEdge) :
    ∀ (ts : List (Fin L.length × Bool)) y x, IsListWalk L y ts x →
      ∃ ps, IsListWalk L y ps x ∧ (∀ p ∈ ps, p ∈ ts) ∧ (walkVerts L y ps).Nodup ∧
        (ps.map Prod.fst).Nodup := by
  intro ts
  induction ts with
  | nil =>
    intro y x hw
    exact ⟨[], hw, by simp, by simp [walkVerts], by simp⟩
  | cons t ts ih =>
    intro y x hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨ps, hps, hsub, hnd, hnd2⟩ := ih _ x h2
    by_cases hy : y ∈ walkVerts L ((L.get t.1).dst t.2) ps
    · obtain ⟨A, B, rfl, hB, hsl⟩ := walk_suffix L _ _ x y hps hy
      refine ⟨B, hB, fun p hp => List.mem_cons_of_mem _ (hsub p (by simp [hp])), hsl.nodup hnd, ?_⟩
      simp only [List.map_append] at hnd2
      exact (List.nodup_append.mp hnd2).2.1
    · refine ⟨t :: ps, ⟨h1, hps⟩, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (hsub p hp)
      · simp only [walkVerts]
        exact List.nodup_cons.mpr ⟨hy, hnd⟩
      · simp only [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, hnd2⟩
        intro hm
        obtain ⟨p, hp, hpt⟩ := List.mem_map.mp hm
        obtain ⟨hs, hd⟩ := walk_mem_verts L ps _ x hps p hp
        apply hy
        rw [← h1]
        have hr : L.get t.1 = L.get p.1 := by rw [hpt]
        have : (L.get p.1).src t.2 ∈ walkVerts L ((L.get t.1).dst t.2) ps := by
          rcases src_mem_ends (L.get p.1) t.2 p.2 with h | h
          · rw [h]; exact hs
          · rw [h]; exact hd
        rwa [← hr] at this

theorem walk_verts_eq (L : List ActiveEdge) :
    ∀ (ts : List (Fin L.length × Bool)) a b, IsListWalk L a ts b →
      walkVerts L a ts = ts.map (fun t => (L.get t.1).src t.2) ++ [b] := by
  intro ts
  induction ts with
  | nil => intro a b hw; simp [walkVerts, IsListWalk] at hw ⊢; exact hw
  | cons t ts ih =>
    intro a b hw
    simp only [walkVerts, List.map_cons, List.cons_append, List.cons.injEq]
    exact ⟨hw.1.symm, ih _ _ hw.2⟩

theorem walk_get (L : List ActiveEdge) :
    ∀ (ts : List (Fin L.length × Bool)) a b, IsListWalk L a ts b →
      ∀ j (hj : j < ts.length),
        (L.get ts[j].1).dst ts[j].2 =
          (if h : j + 1 < ts.length then (L.get ts[j+1].1).src ts[j+1].2 else b) := by
  intro ts
  induction ts with
  | nil => intro a b _ j hj; simp at hj
  | cons t ts ih =>
    intro a b hw j hj
    obtain ⟨h1, h2⟩ := hw
    rcases j with _ | j
    · cases ts with
      | nil => simpa [IsListWalk] using h2
      | cons s ts' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons]
        rw [dif_pos (by omega)]
        exact h2.1.symm
    · simp only [List.length_cons] at hj
      have := ih _ b h2 j (by omega)
      simp only [List.getElem_cons_succ, List.length_cons]
      rw [this]
      by_cases hh : j + 1 < ts.length
      · simp [hh]
      · simp [hh]

theorem joins_src_dst (r : ActiveEdge) (d : Bool) : r.Joins (r.src d) (r.dst d) := by
  cases d <;> simp [ActiveEdge.Joins, ActiveEdge.src, ActiveEdge.dst]

theorem cycle_of_walk (L : List ActiveEdge) (a : ℕ) (cyc : List (Fin L.length × Bool))
    (hw : IsListWalk L a cyc a) (hne : cyc ≠ [])
    (hv : (cyc.map (fun t => (L.get t.1).src t.2)).Nodup) (he : (cyc.map Prod.fst).Nodup) :
    ∃ C : ListCycle L, (∀ j, C.edge j ∈ cyc.map Prod.fst) ∧ ∀ p ∈ cyc, ∃ j, C.edge j = p.1 := by
  have hpos : 0 < cyc.length := List.length_pos_iff.mpr hne
  have hget := walk_get L cyc a a hw
  have hhead : (L.get cyc[0].1).src cyc[0].2 = a := by
    cases cyc with
    | nil => exact absurd rfl hne
    | cons t ts => exact hw.1
  refine ⟨{ length := cyc.length, positive := hpos,
            vertex := fun j => (L.get cyc[j.val].1).src cyc[j.val].2,
            edge := fun j => cyc[j.val].1,
            vertices_distinct := ?_, edges_distinct := ?_, incident := ?_ }, ?_, ?_⟩
  · intro j₁ j₂ h
    have h' : (cyc.map (fun t => (L.get t.1).src t.2))[j₁.val]'(by simp) =
        (cyc.map (fun t => (L.get t.1).src t.2))[j₂.val]'(by simp) := by
      simpa using h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hv).mp h')
  · intro j₁ j₂ h
    have h' : (cyc.map Prod.fst)[j₁.val]'(by simp) = (cyc.map Prod.fst)[j₂.val]'(by simp) := by
      simpa using h
    exact Fin.ext ((List.Nodup.getElem_inj_iff he).mp h')
  · intro j
    have hg := hget j.val j.isLt
    have hmod : (j.val + 1) % cyc.length < cyc.length := Nat.mod_lt _ hpos
    have hnext : (L.get cyc[(j.val + 1) % cyc.length].1).src cyc[(j.val + 1) % cyc.length].2 =
        (L.get cyc[j.val].1).dst cyc[j.val].2 := by
      rw [hg]
      by_cases hh : j.val + 1 < cyc.length
      · rw [dif_pos hh]
        simp only [Nat.mod_eq_of_lt hh]
      · rw [dif_neg hh]
        have h0 : (j.val + 1) % cyc.length = 0 := by
          have : j.val + 1 = cyc.length := by omega
          rw [this, Nat.mod_self]
        simp only [h0]
        exact hhead
    show (L.get cyc[j.val].1).Joins _ ((L.get cyc[(j.val + 1) % cyc.length].1).src
      cyc[(j.val + 1) % cyc.length].2)
    rw [hnext]
    exact joins_src_dst _ _
  · intro j
    exact List.mem_map.mpr ⟨cyc[j.val], List.getElem_mem _, rfl⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨k, hk⟩, rfl⟩

theorem walk_to_cycle (L : List ActiveEdge) (a : ℕ) (ts : List (Fin L.length × Bool))
    (i : Fin L.length) (hw : IsListWalk L a ts a) (hc : (ts.map Prod.fst).count i = 1) :
    ∃ C : ListCycle L, (∃ j, C.edge j = i) ∧ ∀ j, C.edge j ∈ ts.map Prod.fst := by
  have hmem : i ∈ ts.map Prod.fst := List.count_pos_iff.mp (by omega)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ht
  have hc' : ((A ++ B).map Prod.fst).count t.1 = 0 := by
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hc ⊢
    omega
  obtain ⟨c, hA, hB⟩ := (walk_append L A (t :: B) a a).mp hw
  obtain ⟨hc1, hB'⟩ := hB
  have hBA : IsListWalk L ((L.get t.1).dst t.2) (B ++ A) ((L.get t.1).src t.2) :=
    (walk_append L B A _ _).mpr ⟨a, hB', by rw [hc1]; exact hA⟩
  obtain ⟨ps, hps, hsub, hnd, hnd2⟩ := simple_path L _ _ _ hBA
  have hsub' : ∀ p ∈ ps, p ∈ A ++ B := fun p hp => by
    have := hsub p hp
    simp only [List.mem_append] at this ⊢
    tauto
  have hnot : t.1 ∉ ps.map Prod.fst := by
    intro hm
    obtain ⟨p, hp, hpt⟩ := List.mem_map.mp hm
    have : t.1 ∈ (A ++ B).map Prod.fst := List.mem_map.mpr ⟨p, hsub' p hp, hpt⟩
    have := List.count_pos_iff.mpr this
    omega
  have hcyc : IsListWalk L ((L.get t.1).src t.2) (t :: ps) ((L.get t.1).src t.2) := ⟨rfl, hps⟩
  have hv : ((t :: ps).map (fun t => (L.get t.1).src t.2)).Nodup := by
    rw [walk_verts_eq L ps _ _ hps] at hnd
    rw [List.map_cons]
    exact (List.perm_append_singleton _ _).nodup_iff.mp hnd
  have he : ((t :: ps).map Prod.fst).Nodup := by
    rw [List.map_cons]; exact List.nodup_cons.mpr ⟨hnot, hnd2⟩
  obtain ⟨C, hC1, hC2⟩ := cycle_of_walk L _ (t :: ps) hcyc (by simp) hv he
  refine ⟨C, hC2 t (by simp), fun j => ?_⟩
  obtain ⟨p, hp, hpj⟩ := List.mem_map.mp (hC1 j)
  rw [← hpj]
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · have := hsub' p hp
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto

theorem subperm_map' {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.map f, hp.map f, hs.map f⟩

theorem ofFn_get_subperm (L : List ActiveEdge) {k : ℕ} (e : Fin k → Fin L.length)
    (he : Function.Injective e) : (List.ofFn (fun i => L.get (e i))).Subperm L := by
  have h1 : (List.ofFn e).Subperm (List.finRange L.length) :=
    (List.nodup_ofFn.mpr he).subperm (fun x _ => List.mem_finRange x)
  have h2 := subperm_map' L.get h1
  rw [List.map_ofFn, List.map_get_finRange] at h2
  exact h2

theorem cycle_transfer {L₁ L₂ : List ActiveEdge} (f : ActiveEdge → ActiveEdge)
    (hf : ∀ e, (f e).u = e.u ∧ (f e).v = e.v) (C : ListCycle L₁) (g : ℕ → ℕ)
    (hg : ∀ j : Fin C.length, L₂[g j]? = some (f (L₁.get (C.edge j))))
    (hinj : ∀ j₁ j₂ : Fin C.length, g j₁ = g j₂ → j₁ = j₂) :
    ∃ C' : ListCycle L₂, cycleEdges C' = (cycleEdges C).map f := by
  have hlt : ∀ j : Fin C.length, g j < L₂.length := fun j =>
    (List.getElem?_eq_some_iff.mp (hg j)).1
  have hval : ∀ j : Fin C.length, L₂.get ⟨g j, hlt j⟩ = f (L₁.get (C.edge j)) := fun j => by
    obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp (hg j)
    simpa using h
  refine ⟨{ length := C.length, positive := C.positive, vertex := C.vertex,
            edge := fun j => ⟨g j, hlt j⟩, vertices_distinct := C.vertices_distinct,
            edges_distinct := fun j₁ j₂ h => hinj j₁ j₂ (by simpa using congrArg Fin.val h),
            incident := fun j => ?_ }, ?_⟩
  · have hi := C.incident j
    show (L₂.get ⟨g j, hlt j⟩).Joins _ _
    rw [hval j]
    obtain ⟨hu, hv⟩ := hf (L₁.get (C.edge j))
    unfold ActiveEdge.Joins at hi ⊢
    rw [hu, hv]
    exact hi
  · simp only [cycleEdges, List.map_ofFn]
    congr 1
    funext j
    exact hval j

theorem cycle_of_subperm {L₁ L₂ : List ActiveEdge} (f : ActiveEdge → ActiveEdge)
    (hf : ∀ e, (f e).u = e.u ∧ (f e).v = e.v) (C : ListCycle L₁)
    (h : ((cycleEdges C).map f).Subperm L₂) :
    ∃ C' : ListCycle L₂, cycleEdges C' = (cycleEdges C).map f := by
  obtain ⟨g, hg1, hg2⟩ := subperm_pos h
  refine cycle_transfer f hf C g (fun j => ?_)
    (fun j₁ j₂ h => Fin.ext (hg2 _ _ (by simp [cycleEdges]) (by simp [cycleEdges]) h))
  rw [hg1 j (by simp [cycleEdges])]
  simp [cycleEdges, List.getElem?_ofFn]

noncomputable def bott {L : List ActiveEdge} (C : ListCycle L) : EReal :=
  ⨅ i : Fin C.length, ((L.get (C.edge i)).label : EReal)

theorem bott_eq {L : List ActiveEdge} (C : ListCycle L) :
    ∃ j, bott C = ((L.get (C.edge j)).label : EReal) := by
  have : Nonempty (Fin C.length) := ⟨⟨0, C.positive⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin C.length => ((L.get (C.edge i)).label : EReal))
  exact ⟨j, hj.symm⟩

theorem thr_attained {L : List ActiveEdge} (h : ListCyclic L) :
    ∃ C : ListCycle L, listThreshold L = bott C := by
  have hfin : (Set.range (fun C : ListCycle L => bott C)).Finite := by
    apply Set.Finite.subset (L.map (fun e => (e.label : EReal))).toFinset.finite_toSet
    rintro _ ⟨C, rfl⟩
    obtain ⟨j, hj⟩ := bott_eq C
    simp only [hj, List.coe_toFinset, Set.mem_setOf_eq, List.mem_map]
    exact ⟨_, List.get_mem _ _, rfl⟩
  have hne : (Set.range (fun C : ListCycle L => bott C)).Nonempty := ⟨_, ⟨h.some, rfl⟩⟩
  obtain ⟨C, hC⟩ := hne.csSup_mem hfin
  refine ⟨C, ?_⟩
  rw [listThreshold, ← sSup_range]
  exact hC.symm

theorem thr_empty {L : List ActiveEdge} (h : ¬ ListCyclic L) : listThreshold L = ⊥ := by
  have : IsEmpty (ListCycle L) := not_nonempty_iff.mp h
  simp [listThreshold]

theorem part_f (L : List ActiveEdge) : ListCyclic L ↔ listThreshold L ≠ ⊥ := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := thr_attained h
    obtain ⟨j, hj⟩ := bott_eq C
    rw [hC, hj]
    exact EReal.coe_ne_bot _
  · intro h
    by_contra h'
    exact h (thr_empty h')

theorem part_e (L : List ActiveEdge) :
    listThreshold L = ⊥ ∨ ∃ e ∈ L, listThreshold L = (e.label : EReal) := by
  by_cases h : ListCyclic L
  · obtain ⟨C, hC⟩ := thr_attained h
    obtain ⟨j, hj⟩ := bott_eq C
    exact Or.inr ⟨_, List.get_mem _ _, hC.trans hj⟩
  · exact Or.inl (thr_empty h)

theorem part_b (L : List ActiveEdge) (C : ListCycle L) : (cycleEdges C).Subperm L :=
  ofFn_get_subperm L C.edge C.edges_distinct

theorem part_d (L : List ActiveEdge) (t : ℝ) :
    (t : EReal) ≤ listThreshold L ↔ ListCyclic (L.filter (fun e => decide (t ≤ e.label))) := by
  constructor
  · intro h
    have hcyc : ListCyclic L := by
      by_contra h'
      rw [thr_empty h'] at h
      exact absurd h (not_le.mpr (EReal.bot_lt_coe t))
    obtain ⟨C, hC⟩ := thr_attained hcyc
    rw [hC, bott, le_iInf_iff] at h
    have hall : ∀ x ∈ cycleEdges C, decide (t ≤ x.label) = true := by
      intro x hx
      simp only [cycleEdges, List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      simpa using h j
    have hs : ((cycleEdges C).map id).Subperm (L.filter (fun e => decide (t ≤ e.label))) := by
      rw [List.map_id]
      have := (part_b L C).filter (fun e => decide (t ≤ e.label))
      rwa [List.filter_eq_self.mpr hall] at this
    obtain ⟨C', -⟩ := cycle_of_subperm id (fun e => ⟨rfl, rfl⟩) C hs
    exact ⟨C'⟩
  · rintro ⟨C'⟩
    have hs : ((cycleEdges C').map id).Subperm L := by
      rw [List.map_id]
      exact (part_b _ C').trans List.filter_sublist.subperm
    obtain ⟨C'', hC''⟩ := cycle_of_subperm id (fun e => ⟨rfl, rfl⟩) C' hs
    rw [List.map_id] at hC''
    have hlab : ∀ j, (t : EReal) ≤ ((L.get (C''.edge j)).label : EReal) := by
      intro j
      have hm : L.get (C''.edge j) ∈ cycleEdges C' := by
        rw [← hC'']
        simp only [cycleEdges, List.mem_ofFn]
        exact ⟨j, rfl⟩
      simp only [cycleEdges, List.mem_ofFn] at hm
      obtain ⟨k, hk⟩ := hm
      have := List.get_mem (L.filter (fun e => decide (t ≤ e.label))) (C'.edge k)
      rw [hk] at this
      have := (List.mem_filter.mp this).2
      exact_mod_cast (by simpa using this)
    calc (t : EReal) ≤ bott C'' := le_iInf hlab
      _ ≤ listThreshold L := le_iSup (fun C : ListCycle L => bott C) C''

theorem part_c (L₁ L₂ : List ActiveEdge) (f : ActiveEdge → ActiveEdge)
    (hf : ∀ e, (f e).u = e.u ∧ (f e).v = e.v) (h : (L₁.map f).Subperm L₂)
    (C : ListCycle L₁) : ∃ C' : ListCycle L₂, cycleEdges C' = (cycleEdges C).map f :=
  cycle_of_subperm f hf C ((subperm_map' f (part_b L₁ C)).trans h)

end GirthFiltering.RandomFiltering.ApiAux

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.ApiAux in
theorem solution :
    (∀ (L : List ActiveEdge) (a : ℕ) (ts : List (Fin L.length × Bool)) (i : Fin L.length),
      IsListWalk L a ts a → (ts.map Prod.fst).count i = 1 →
      ∃ C : ListCycle L, (∃ j, C.edge j = i) ∧ ∀ j, C.edge j ∈ ts.map Prod.fst) ∧
    (∀ (L : List ActiveEdge) (C : ListCycle L), (cycleEdges C).Subperm L) ∧
    (∀ (L₁ L₂ : List ActiveEdge) (f : ActiveEdge → ActiveEdge),
      (∀ e, (f e).u = e.u ∧ (f e).v = e.v) → (L₁.map f).Subperm L₂ →
      ∀ C : ListCycle L₁, ∃ C' : ListCycle L₂, cycleEdges C' = (cycleEdges C).map f) ∧
    (∀ (L : List ActiveEdge) (t : ℝ),
      (t : EReal) ≤ listThreshold L ↔ ListCyclic (L.filter (fun e => decide (t ≤ e.label)))) ∧
    (∀ L : List ActiveEdge, listThreshold L = ⊥ ∨ ∃ e ∈ L, listThreshold L = (e.label : EReal)) ∧
    (∀ L : List ActiveEdge, ListCyclic L ↔ listThreshold L ≠ ⊥) :=
  ⟨fun L a ts i hw hc => walk_to_cycle L a ts i hw hc, part_b, part_c, part_d, part_e, part_f⟩
