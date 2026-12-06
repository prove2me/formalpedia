-- Prove2me | solution 1 for RandTreeUniv.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T03:36:49.635532+00:00
-- url     : https://prove2.me/submissions/24513e2f-b13b-49c0-8d91-789f12851571

import Mathlib

set_option autoImplicit false

open scoped Classical

namespace RandTreeUniv

namespace TreeSplit

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)

/-- Depth below the root `r`. -/
noncomputable abbrev d (w : V) : ℕ := T.dist r w

/-- The parent of `w` (towards `r`); the root is its own parent. -/
noncomputable def par (w : V) : V :=
  if h : ∃ y, T.Adj w y ∧ T.dist r y + 1 = T.dist r w then h.choose else r

variable {T}

theorem exists_par (hT : T.IsTree) {w : V} (hw : w ≠ r) :
    ∃ y, T.Adj w y ∧ T.dist r y + 1 = T.dist r w := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w r
  cases p with
  | nil => exact absurd rfl hw
  | cons h q =>
    rename_i y
    refine ⟨y, h, ?_⟩
    have h1 : T.dist y r ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    rw [SimpleGraph.dist_comm] at h1
    rw [SimpleGraph.dist_comm (u := w)] at hp
    rcases hT.dist_eq_dist_add_one_of_adj r h with h2 | h2 <;> omega

theorem par_spec (hT : T.IsTree) {w : V} (hw : w ≠ r) :
    T.Adj w (par T r w) ∧ T.dist r (par T r w) + 1 = T.dist r w := by
  have h := exists_par r hT hw
  unfold par
  rw [dif_pos h]
  exact h.choose_spec

theorem par_root : par T r r = r := by
  unfold par
  rw [dif_neg]
  rintro ⟨y, _, hy⟩
  simp at hy

theorem dist_par (hT : T.IsTree) (w : V) : T.dist r (par T r w) = T.dist r w - 1 := by
  by_cases hw : w = r
  · subst hw; rw [par_root]; simp
  · have := (par_spec r hT hw).2; omega

theorem dist_iter (hT : T.IsTree) (w : V) :
    ∀ j, T.dist r ((par T r)^[j] w) = T.dist r w - j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', dist_par r hT, ih]; omega

theorem eq_root_of_dist (hT : T.IsTree) {w : V} (h : T.dist r w = 0) : w = r := by
  rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 h with h | h
  · exact h.symm
  · exact absurd (hT.connected r w) h

theorem iter_dist_eq_root (hT : T.IsTree) (w : V) : (par T r)^[T.dist r w] w = r :=
  eq_root_of_dist r hT (by rw [dist_iter r hT]; simp)

theorem par_ne_self (hT : T.IsTree) {w : V} (hw : w ≠ r) : par T r w ≠ w :=
  (par_spec r hT hw).1.ne.symm

/-- The neighbour of `v` closer to `r` is unique. -/
theorem par_unique (hT : T.IsTree) {v y : V} (hadj : T.Adj v y)
    (hd : T.dist r y + 1 = T.dist r v) : y = par T r v := by
  have hv : v ≠ r := by
    intro h; subst h; simp at hd
  obtain ⟨hz, hzd⟩ := par_spec r hT hv
  set z := par T r v
  have notin : ∀ (a : V) (p : T.Walk r a), p.length = T.dist r a → T.dist r a < T.dist r v →
      v ∉ p.support := by
    intro a p hp ha hvp
    have := (p.takeUntil v hvp).length
    have h1 : T.dist r v ≤ (p.takeUntil v hvp).length := SimpleGraph.dist_le _
    have h2 := p.length_takeUntil_le_length hvp
    omega
  obtain ⟨p, hp, hpl⟩ := (hT.connected r y).exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := (hT.connected r z).exists_path_of_dist
  have h1 := hp.concat (notin y p hpl (by omega)) hadj.symm
  have h2 := hq.concat (notin z q hql (by omega)) hz.symm
  have heq := (hT.existsUnique_path r v).unique h1 h2
  have := congrArg SimpleGraph.Walk.penultimate heq
  rwa [SimpleGraph.Walk.penultimate_concat, SimpleGraph.Walk.penultimate_concat] at this

theorem adj_par (hT : T.IsTree) {u v : V} (h : T.Adj u v) : v = par T r u ∨ u = par T r v := by
  rcases hT.dist_eq_dist_add_one_of_adj r h with h2 | h2
  · exact Or.inl (par_unique r hT h h2.symm)
  · exact Or.inr (par_unique r hT h.symm h2.symm)

/-- The subtree below `x`. -/
noncomputable def D (x : V) : Finset V := Finset.univ.filter fun w => ∃ k, (par T r)^[k] w = x

variable (T) in
/-- The children of `x`. -/
noncomputable def ch (x : V) : Finset V := Finset.univ.filter fun c => c ≠ r ∧ par T r c = x

theorem mem_D {x w : V} : w ∈ D (T := T) r x ↔ ∃ k, (par T r)^[k] w = x := by
  simp [D]

theorem self_mem_D (x : V) : x ∈ D (T := T) r x := (mem_D r).2 ⟨0, rfl⟩

theorem par_mem_D {x w : V} (hw : w ∈ D (T := T) r x) (hne : w ≠ x) : par T r w ∈ D (T := T) r x := by
  obtain ⟨k, hk⟩ := (mem_D r).1 hw
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact (mem_D r).2 ⟨k, by rwa [← Function.iterate_succ_apply]⟩

theorem mem_D_of_par {x w : V} (hw : par T r w ∈ D (T := T) r x) : w ∈ D (T := T) r x := by
  obtain ⟨k, hk⟩ := (mem_D r).1 hw
  exact (mem_D r).2 ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem D_root (hT : T.IsTree) : D (T := T) r r = Finset.univ := by
  ext w; simp only [Finset.mem_univ, iff_true]
  exact (mem_D r).2 ⟨_, iter_dist_eq_root r hT w⟩

theorem dist_le_of_mem_D (hT : T.IsTree) {x w : V} (hw : w ∈ D (T := T) r x) :
    T.dist r x ≤ T.dist r w := by
  obtain ⟨k, hk⟩ := (mem_D r).1 hw
  have := dist_iter r hT w k
  rw [hk] at this; omega

theorem dist_ch (hT : T.IsTree) {x c : V} (hc : c ∈ ch T r x) : T.dist r c = T.dist r x + 1 := by
  simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have := (par_spec r hT hc.1).2
  rw [hc.2] at this; omega

theorem ch_D_sub (hT : T.IsTree) {x c : V} (hc : c ∈ ch T r x) : D (T := T) r c ⊆ D (T := T) r x := by
  intro w hw
  have hcx : par T r c = x := by simp only [ch, Finset.mem_filter] at hc; exact hc.2.2
  obtain ⟨k, hk⟩ := (mem_D r).1 hw
  exact (mem_D r).2 ⟨k + 1, by rw [Function.iterate_succ_apply' (par T r) k w, hk, hcx]⟩

theorem not_mem_D_ch (hT : T.IsTree) {x c : V} (hc : c ∈ ch T r x) : x ∉ D (T := T) r c := by
  intro h
  have := dist_le_of_mem_D r hT h
  have := dist_ch r hT hc
  omega

theorem par_not_mem_D (hT : T.IsTree) {x : V} (hx : x ≠ r) : par T r x ∉ D (T := T) r x := by
  intro h
  have := dist_le_of_mem_D r hT h
  have := (par_spec r hT hx).2
  omega

/-- A vertex `w ≠ x` of `D x` lies below a child of `x`. -/
theorem exists_ch (hT : T.IsTree) {x w : V} (hw : w ∈ D (T := T) r x) (hne : w ≠ x) :
    ∃ c ∈ ch T r x, w ∈ D (T := T) r c := by
  have hex : ∃ k, (par T r)^[k] w = x := (mem_D r).1 hw
  let k := Nat.find hex
  have hk : (par T r)^[k] w = x := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0] at hk; exact hne hk
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmin : (par T r)^[j] w ≠ x := Nat.find_min hex (by omega)
  refine ⟨(par T r)^[j] w, ?_, (mem_D r).2 ⟨j, rfl⟩⟩
  have hpx : par T r ((par T r)^[j] w) = x := by
    rw [← Function.iterate_succ_apply' (par T r) j w]; rw [hj] at hk; exact hk
  simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, hpx⟩
  intro hr
  rw [hr, par_root] at hpx
  exact hmin (hr.trans hpx)

theorem D_ch_disjoint (hT : T.IsTree) {x c c' : V} (hc : c ∈ ch T r x) (hc' : c' ∈ ch T r x)
    {w : V} (hw : w ∈ D (T := T) r c) (hw' : w ∈ D (T := T) r c') : c = c' := by
  obtain ⟨a, ha⟩ := (mem_D r).1 hw
  obtain ⟨b, hb⟩ := (mem_D r).1 hw'
  have h1 := dist_iter r hT w a
  have h2 := dist_iter r hT w b
  rw [ha] at h1; rw [hb] at h2
  have h3 := dist_ch r hT hc
  have h4 := dist_ch r hT hc'
  have hab : a = b := by omega
  rw [← ha, ← hb, hab]

/-- Connectivity of an induced subgraph closed under parents (except at the target). -/
theorem induce_connected (hT : T.IsTree) (s : Finset V) (t : V) (ht : t ∈ s)
    (h : ∀ w ∈ s, w ≠ t → par T r w ∈ s ∧ T.Adj w (par T r w)) :
    (T.induce (s : Set V)).Connected := by
  have key : ∀ n, ∀ w (hw : w ∈ s), T.dist r w = n →
      (T.induce (s : Set V)).Reachable ⟨w, hw⟩ ⟨t, ht⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw hn
      by_cases hwt : w = t
      · subst hwt; exact SimpleGraph.Reachable.refl _
      · obtain ⟨hp, hadj⟩ := h w hw hwt
        have hwr : w ≠ r := by
          intro hr; rw [hr, par_root] at hadj; exact T.loopless.irrefl _ hadj
        have hd := (par_spec r hT hwr).2
        have hstep : (T.induce (s : Set V)).Adj ⟨w, hw⟩ ⟨par T r w, hp⟩ := by
          simpa using hadj
        exact hstep.reachable.trans (ih _ (by omega) _ hp rfl)
  have hne : Nonempty (s : Set V) := ⟨⟨t, ht⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro a b
  exact (key _ a.1 a.2 rfl).trans (key _ b.1 b.2 rfl).symm

end TreeSplit

open TreeSplit in
theorem lemma_6_1 {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (Q : Finset V) :
    ∃ (W₁ W₂ : Finset V) (x : V),
      (T.induce (W₁ : Set V)).Connected ∧ (T.induce (W₂ : Set V)).Connected ∧
      W₁ ∩ W₂ = {x} ∧ (∀ v, v ∈ W₁ ∨ v ∈ W₂) ∧
      (∀ u v, T.Adj u v → (u ∈ W₁ ∧ v ∈ W₁) ∨ (u ∈ W₂ ∧ v ∈ W₂)) ∧
      Q.card ≤ 3 * (W₁ ∩ Q).card ∧ Q.card ≤ 3 * (W₂ ∩ Q).card := by
  obtain ⟨r⟩ := hT.connected.nonempty
  set n := Q.card
  -- choose `x` with a minimal subtree carrying at least a third of `Q`
  have hne : (Finset.univ.filter fun x => n ≤ 3 * (D (T := T) r x ∩ Q).card).Nonempty :=
    ⟨r, by simp [D_root r hT, n]; omega⟩
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image _ (fun x => (D (T := T) r x).card) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hxmin
  have hsmall : ∀ c ∈ ch T r x, 3 * (D (T := T) r c ∩ Q).card < n := by
    intro c hc
    by_contra hcon
    have := hxmin c (by omega)
    have hlt : (D (T := T) r c).card < (D (T := T) r x).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨ch_D_sub r hT hc, fun h =>
        not_mem_D_ch r hT hc (h ▸ self_mem_D r x)⟩)
    omega
  -- the part `W₁ S` for a set `S` of children
  let W : Finset V → Finset V := fun S => insert x (S.biUnion (D (T := T) r))
  have hDx : W (ch T r x) = D (T := T) r x := by
    ext w
    simp only [W, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨c, hc, hw⟩)
      · exact self_mem_D r w
      · exact ch_D_sub r hT hc hw
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr (exists_ch r hT hw hwx)
  have hne2 : ((ch T r x).powerset.filter fun S => n ≤ 3 * (W S ∩ Q).card).Nonempty :=
    ⟨ch T r x, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, hDx ▸ hx⟩⟩
  obtain ⟨S, hS, hSmin⟩ := Finset.exists_min_image _ Finset.card hne2
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hSmin
  set W₁ := W S with hW₁
  set W₂ := (Finset.univ \ W₁) ∪ {x} with hW₂
  have hxW₁ : x ∈ W₁ := Finset.mem_insert_self _ _
  have hW₁D : W₁ ⊆ D (T := T) r x := by
    rw [← hDx]; intro w; simp only [W, hW₁, Finset.mem_insert, Finset.mem_biUnion]
    rintro (h | ⟨c, hc, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hS.1 hc, hw⟩
  have memW₁ : ∀ w, w ∈ W₁ ↔ w = x ∨ ∃ c ∈ S, w ∈ D (T := T) r c := by
    intro w; simp [hW₁, W]
  have memW₂ : ∀ w, w ∈ W₂ ↔ w ∉ W₁ ∨ w = x := by
    intro w; simp [hW₂, or_comm]
  -- the vertices of W₁ other than x have their parent in W₁
  have up₁ : ∀ w ∈ W₁, w ≠ x → par T r w ∈ W₁ ∧ T.Adj w (par T r w) := by
    intro w hw hwx
    obtain ⟨c, hc, hwc⟩ := ((memW₁ w).1 hw).resolve_left hwx
    have hcch := hS.1 hc
    have hcr : c ≠ r ∧ par T r c = x := by
      simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hcch; exact hcch
    have hwr : w ≠ r := by
      intro hwr
      have := dist_le_of_mem_D r hT hwc
      rw [hwr, SimpleGraph.dist_self] at this
      have := dist_ch r hT hcch
      omega
    refine ⟨?_, (par_spec r hT hwr).1⟩
    by_cases hwc' : w = c
    · subst hwc'; rw [hcr.2]; exact hxW₁
    · exact (memW₁ _).2 (Or.inr ⟨c, hc, par_mem_D r hwc hwc'⟩)
  have hrW₂ : r ∈ W₂ := by
    rw [memW₂]
    by_cases hxr : x = r
    · exact Or.inr hxr.symm
    · left; intro h
      have := hW₁D h
      have := dist_le_of_mem_D r hT this
      rw [SimpleGraph.dist_self] at this
      exact hxr (eq_root_of_dist r hT (by omega))
  have up₂ : ∀ w ∈ W₂, w ≠ r → par T r w ∈ W₂ ∧ T.Adj w (par T r w) := by
    intro w hw hwr
    refine ⟨?_, (par_spec r hT hwr).1⟩
    rw [memW₂] at hw ⊢
    rcases hw with hw | rfl
    · by_cases hpx : par T r w = x
      · exact Or.inr hpx
      · left; intro hp
        obtain ⟨c, hc, hpc⟩ := ((memW₁ _).1 hp).resolve_left hpx
        exact hw ((memW₁ w).2 (Or.inr ⟨c, hc, mem_D_of_par r hpc⟩))
    · left; intro hp
      exact par_not_mem_D r hT hwr (hW₁D hp)
  refine ⟨W₁, W₂, x, induce_connected r hT W₁ x hxW₁ up₁,
    induce_connected r hT W₂ r hrW₂ up₂, ?_, ?_, ?_, ?_, ?_⟩
  · ext w; simp only [Finset.mem_inter, Finset.mem_singleton, memW₂]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h1 h2
      · exact h2
    · rintro rfl; exact ⟨hxW₁, Or.inr rfl⟩
  · intro v; by_cases h : v ∈ W₁
    · exact Or.inl h
    · exact Or.inr ((memW₂ v).2 (Or.inl h))
  · intro u v huv
    have key : ∀ a b, T.Adj a b → b = par T r a →
        (a ∈ W₁ ∧ b ∈ W₁) ∨ (a ∈ W₂ ∧ b ∈ W₂) := by
      intro a b hab hb
      have har : a ≠ r := by
        intro h; rw [h, par_root] at hb; rw [h, hb] at hab; exact T.loopless.irrefl _ hab
      by_cases ha : a ∈ W₁
      · by_cases hax : a = x
        · right
          refine ⟨(memW₂ a).2 (Or.inr hax), ?_⟩
          have := (up₂ a ((memW₂ a).2 (Or.inr hax)) har).1
          rwa [← hb] at this
        · left; exact ⟨ha, hb ▸ (up₁ a ha hax).1⟩
      · right
        have := (up₂ a ((memW₂ a).2 (Or.inl ha)) har).1
        exact ⟨(memW₂ a).2 (Or.inl ha), hb ▸ this⟩
    rcases adj_par r hT huv with h | h
    · exact key u v huv h
    · rcases key v u huv.symm h with h' | h'
      · exact Or.inl ⟨h'.2, h'.1⟩
      · exact Or.inr ⟨h'.2, h'.1⟩
  · exact hS.2
  · -- the complement of W₁ carries the rest of Q
    have hc : ((Finset.univ \ W₁) ∩ Q).card + (W₁ ∩ Q).card = n := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; by_cases h : w ∈ W₁ <;> simp [h]
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h1.1.2 h2.1
    have hle : ((Finset.univ \ W₁) ∩ Q).card ≤ (W₂ ∩ Q).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right Finset.subset_union_left)
    by_cases hSe : S = ∅
    · have : W₁ = {x} := by simp [hW₁, W, hSe]
      have h2 : W₂ = Finset.univ := by
        ext w; simp only [memW₂, this, Finset.mem_singleton, Finset.mem_univ, iff_true]; tauto
      rw [h2, Finset.univ_inter]
      omega
    · obtain ⟨c, hcS⟩ := Finset.nonempty_iff_ne_empty.2 hSe
      have h1 : 3 * (W (S.erase c) ∩ Q).card < n := by
        by_contra hcon
        have := hSmin (S.erase c) ⟨(Finset.erase_subset _ _).trans hS.1, by omega⟩
        have := Finset.card_erase_lt_of_mem hcS
        omega
      have h2 := hsmall c (hS.1 hcS)
      have hsub : W₁ ∩ Q ⊆ (W (S.erase c) ∩ Q) ∪ (D (T := T) r c ∩ Q) := by
        intro w hw
        simp only [Finset.mem_inter] at hw
        obtain ⟨hw1, hwQ⟩ := hw
        simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_erase]
        rcases (memW₁ w).1 hw1 with h | ⟨c', hc', hwc'⟩
        · exact Or.inl ⟨Or.inl h, hwQ⟩
        · by_cases hcc : c' = c
          · subst hcc; exact Or.inr ⟨hwc', hwQ⟩
          · exact Or.inl ⟨Or.inr ⟨c', ⟨hcc, hc'⟩, hwc'⟩, hwQ⟩
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega

end RandTreeUniv

open RandTreeUniv in
theorem solution {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (Q : Finset V) :
    ∃ (W₁ W₂ : Finset V) (x : V),
      (T.induce (W₁ : Set V)).Connected ∧ (T.induce (W₂ : Set V)).Connected ∧
      W₁ ∩ W₂ = {x} ∧ (∀ v, v ∈ W₁ ∨ v ∈ W₂) ∧
      (∀ u v, T.Adj u v → (u ∈ W₁ ∧ v ∈ W₁) ∨ (u ∈ W₂ ∧ v ∈ W₂)) ∧
      Q.card ≤ 3 * (W₁ ∩ Q).card ∧ Q.card ≤ 3 * (W₂ ∩ Q).card :=
  RandTreeUniv.lemma_6_1 T hT Q
