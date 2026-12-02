-- Prove2me | solution 1 for ShortestPlanarDisjoint.Main.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:51:16.732164+00:00
-- url     : https://prove2.me/submissions/afed5cc0-eae4-4d8b-a5f7-57afc446db45

import Mathlib
import Definitions.hex_21.hex_38.Def_ShortestPlanarDisjoint_Main_DiskState

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.P52

theorem uniq_aux {α : Type*} (r : α → ℕ) (m1 m2 : α → α)
    (inv1 : Function.Involutive m1) (inv2 : Function.Involutive m2)
    (nc1 : ∀ p u, r p < r (m1 p) → r u < r (m1 u) →
      ¬ (r p < r u ∧ r u < r (m1 p) ∧ r (m1 p) < r (m1 u)))
    (hopen : ∀ p, r p < r (m1 p) ↔ r p < r (m2 p))
    (c : α) (o1 o2 : α) (h1 : m1 c = o1) (h2 : m2 c = o2)
    (hr1 : r o1 < r c) (hr2 : r o2 < r c) (hlt : r o1 < r o2)
    (hinj : Function.Injective r)
    (IH : ∀ c', r c' < r c → r (m1 c') < r c' → m1 c' = m2 c') : False := by
  have hm1 : m1 o1 = c := by rw [← h1, inv1]
  have hm2 : m2 o2 = c := by rw [← h2, inv2]
  have o2open2 : r o2 < r (m2 o2) := by rw [hm2]; exact hr2
  have o2open1 : r o2 < r (m1 o2) := (hopen o2).2 o2open2
  have o1open1 : r o1 < r (m1 o1) := by rw [hm1]; exact hr1
  have hc'c : r (m1 o2) < r c := by
    by_contra hge
    have hne : r c ≠ r (m1 o2) := by
      intro h
      have h' : c = m1 o2 := hinj h
      have : o2 = o1 := by rw [← h1, h', inv1]
      subst this; exact lt_irrefl _ hlt
    have hgt : r c < r (m1 o2) := by omega
    exact nc1 o1 o2 o1open1 o2open1 ⟨hlt, by rw [hm1]; exact hr2, by rw [hm1]; exact hgt⟩
  have hcl : r (m1 (m1 o2)) < r (m1 o2) := by rw [inv1]; exact o2open1
  have h3 := IH (m1 o2) hc'c hcl
  have e : m2 (m1 o2) = o2 := by rw [← h3]; exact inv1 o2
  have e2 : m2 o2 = m1 o2 := by
    have := congrArg m2 e
    rw [inv2 (m1 o2)] at this
    exact this.symm
  have hceq : c = m1 o2 := by rw [← hm2, e2]
  rw [← hceq] at hc'c
  exact lt_irrefl _ hc'c

theorem uniq {α : Type*} (r : α → ℕ) (hinj : Function.Injective r) (m1 m2 : α → α)
    (inv1 : Function.Involutive m1) (inv2 : Function.Involutive m2)
    (nf1 : ∀ p, m1 p ≠ p) (nf2 : ∀ p, m2 p ≠ p)
    (nc1 : ∀ p u, r p < r (m1 p) → r u < r (m1 u) →
      ¬ (r p < r u ∧ r u < r (m1 p) ∧ r (m1 p) < r (m1 u)))
    (nc2 : ∀ p u, r p < r (m2 p) → r u < r (m2 u) →
      ¬ (r p < r u ∧ r u < r (m2 p) ∧ r (m2 p) < r (m2 u)))
    (hopen : ∀ p, r p < r (m1 p) ↔ r p < r (m2 p)) : m1 = m2 := by
  have clos : ∀ n, ∀ c, r c = n → r (m1 c) < r c → m1 c = m2 c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hcl
      have hcl2 : r (m2 c) < r c := by
        have h1 : ¬ r c < r (m1 c) := by omega
        have h2 : ¬ r c < r (m2 c) := fun h => h1 ((hopen c).2 h)
        have h3 : r (m2 c) ≠ r c := fun h => nf2 c (hinj h)
        omega
      have IH : ∀ c', r c' < r c → r (m1 c') < r c' → m1 c' = m2 c' :=
        fun c' h h' => ih (r c') (hc ▸ h) c' rfl h'
      by_contra hne
      have hne' : r (m1 c) ≠ r (m2 c) := fun h => hne (hinj h)
      rcases lt_or_gt_of_ne hne' with h | h
      · exact uniq_aux r m1 m2 inv1 inv2 nc1 hopen c _ _ rfl rfl hcl hcl2 h hinj IH
      · refine uniq_aux r m2 m1 inv2 inv1 nc2 (fun p => (hopen p).symm) c _ _ rfl rfl hcl2 hcl h hinj ?_
        intro c' a b
        have b' : r (m1 c') < r c' := by
          by_contra hh
          have : r c' < r (m1 c') := by
            have := nf1 c'
            have : r (m1 c') ≠ r c' := fun e => this (hinj e)
            omega
          have := (hopen c').1 this
          omega
        exact (IH c' a b').symm
  funext p
  by_cases hp : r (m1 p) < r p
  · exact clos _ p rfl hp
  · have hp' : r p < r (m1 p) := by
      have : r (m1 p) ≠ r p := fun e => nf1 p (hinj e)
      omega
    have hc : r (m1 (m1 p)) < r (m1 p) := by rw [inv1]; exact hp'
    have h4 := clos _ (m1 p) rfl hc
    have h5 : p = m2 (m1 p) := (inv1 p).symm.trans h4
    calc m1 p = m2 (m2 (m1 p)) := (inv2 _).symm
      _ = m2 p := by rw [← h5]

end ShortestPlanarDisjoint.Main.Dev.P52
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.P52

variable {k f r : ℕ}

def sideSeg (L : DiskLayout k f r) (q : Fin r → ℕ) (side : DiskSide f r) :
    List (DiskEndpoint k r q) :=
  match side with
  | .inl j => (L.block j).map Sum.inl
  | .inr (s, e) => (List.finRange (q s)).map fun i => .inr ⟨s, e, i⟩

theorem endpoints_eq (L : DiskLayout k f r) (q : Fin r → ℕ) :
    L.endpoints q = L.sideOrder.flatMap (sideSeg L q) := by
  unfold DiskLayout.endpoints
  congr 1

theorem endpoints_nodup (L : DiskLayout k f r) (q : Fin r → ℕ) : (L.endpoints q).Nodup := by
  rw [endpoints_eq, List.nodup_flatMap]
  have hb := List.nodup_flatten.1 L.terminals_nodup
  have hblock : ∀ j, (L.block j).Nodup := fun j =>
    hb.1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  have hdis : ∀ j j', j ≠ j' → List.Disjoint (L.block j) (L.block j') := by
    intro j j' hne
    have := List.pairwise_ofFn.1 hb.2
    rcases lt_or_gt_of_ne hne with h | h
    · exact this h
    · exact (this h).symm
  refine ⟨?_, ?_⟩
  · intro side _
    cases side with
    | inl j => exact (hblock j).map Sum.inl_injective
    | inr se =>
      obtain ⟨s, e⟩ := se
      refine (List.nodup_finRange _).map ?_
      intro a b h
      simp at h
      exact h
  · refine L.sides_nodup.imp ?_
    intro a b hab
    simp only [Function.onFun]
    intro x hxa hxb
    cases a with
    | inl j =>
      cases b with
      | inl j' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxa
        obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hxb
        have : y' = y := Sum.inl_injective hyy
        subst this
        exact hdis j j' (fun h => hab (by rw [h])) hy hy'
      | inr se' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxa
        obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hxb
        cases hyy
    | inr se =>
      cases b with
      | inl j' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxa
        obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hxb
        cases hyy
      | inr se' =>
        obtain ⟨s, e⟩ := se
        obtain ⟨s', e'⟩ := se'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxa
        obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hxb
        simp only [sideSeg] at *
        have h1 := Sigma.mk.inj (Sum.inr.inj hyy)
        obtain ⟨hs, hh⟩ := h1
        subst hs
        have := eq_of_heq hh
        simp only [Prod.mk.injEq] at this
        obtain ⟨he, _⟩ := this
        subst he
        exact hab rfl

theorem endpoints_complete (L : DiskLayout k f r) (q : Fin r → ℕ) (p : DiskEndpoint k r q) :
    p ∈ L.endpoints q := by
  rw [endpoints_eq]
  rw [List.mem_flatMap]
  cases p with
  | inl i =>
    obtain ⟨l, hl, hi⟩ := List.mem_flatten.1 (L.terminals_complete i)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    exact ⟨.inl j, L.sides_complete _, List.mem_map.2 ⟨i, hi, rfl⟩⟩
  | inr x =>
    obtain ⟨s, e, i⟩ := x
    exact ⟨.inr (s, e), L.sides_complete _, List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩⟩

instance instLawful (q : Fin r → ℕ) : LawfulBEq (DiskEndpoint k r q) where
  rfl := by
    intro a
    cases a with
    | inl i => change (i == i) = true; exact beq_self_eq_true i
    | inr x => change (x == x) = true; exact beq_self_eq_true x
  eq_of_beq := by
    intro a b h
    cases a with
    | inl i => cases b with
      | inl j => change (i == j) = true at h; rw [eq_of_beq h]
      | inr y => exact nomatch (show false = true from h)
    | inr x => cases b with
      | inl j => exact nomatch (show false = true from h)
      | inr y => change (x == y) = true at h; rw [eq_of_beq h]

theorem idxOf_eq {α : Type*} [BEq α] [LawfulBEq α] {E : List α} (hE : E.Nodup) {n : ℕ} (hn : n < E.length)
    {x : α} (h : E[n] = x) : E.idxOf x = n := by
  subst h; exact hE.idxOf_getElem n hn

/-- rank of a side element, and bounds for everything else -/
theorem rank_side (L : DiskLayout k f r) (q : Fin r → ℕ) (s : Fin r) (e : Bool) :
    ∃ a : ℕ, (∀ j : Fin (q s), L.rank (q := q) (.inr ⟨s, e, j⟩) = a + j.val) ∧
      ∀ p : DiskEndpoint k r q, (∀ j : Fin (q s), p ≠ .inr ⟨s, e, j⟩) →
        L.rank p < a ∨ a + q s ≤ L.rank p := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (L.sides_complete (.inr (s, e)))
  have hE : L.endpoints q = pre.flatMap (sideSeg L q) ++ (sideSeg L q (.inr (s, e)) ++ post.flatMap (sideSeg L q)) := by
    rw [endpoints_eq, hsplit, List.flatMap_append, List.flatMap_cons]
  set A := pre.flatMap (sideSeg L q)
  set B := post.flatMap (sideSeg L q)
  have hS : sideSeg L q (.inr (s, e)) = (List.finRange (q s)).map fun i => .inr ⟨s, e, i⟩ := rfl
  have hnd := endpoints_nodup L q
  have hlenS : (sideSeg L q (.inr (s, e))).length = q s := by simp [hS]
  refine ⟨A.length, ?_, ?_⟩
  · intro j
    unfold DiskLayout.rank
    rw [hE] at hnd ⊢
    have hjl : j.val < (sideSeg L q (.inr (s, e))).length := by rw [hlenS]; exact j.2
    refine idxOf_eq (n := A.length + j.val) hnd (by simp only [List.length_append]; omega) ?_
    rw [List.getElem_append_right (by omega)]
    rw [List.getElem_append_left (by simp only [Nat.add_sub_cancel_left]; exact hjl)]
    simp [hS]
  · intro p hp
    have hmem := endpoints_complete L q p
    rw [hE] at hmem
    unfold DiskLayout.rank
    rw [hE] at hnd ⊢
    rcases List.mem_append.1 hmem with h | h
    · left
      obtain ⟨n, hn, hnp⟩ := List.mem_iff_getElem.1 h
      have : (A ++ (sideSeg L q (.inr (s, e)) ++ B)).idxOf p = n :=
        idxOf_eq (n := n) hnd (by simp only [List.length_append]; omega)
          (by rw [List.getElem_append_left hn]; exact hnp)
      omega
    · rcases List.mem_append.1 h with h | h
      · exfalso
        rw [hS] at h
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact hp j rfl
      · right
        obtain ⟨n, hn, hnp⟩ := List.mem_iff_getElem.1 h
        have : (A ++ (sideSeg L q (.inr (s, e)) ++ B)).idxOf p = A.length + (q s) + n :=
          idxOf_eq (n := A.length + (q s) + n) hnd (by simp only [List.length_append]; omega) (by
            rw [List.getElem_append_right (by omega)]
            rw [List.getElem_append_right (by omega)]
            have e1 : A.length + q s + n - A.length - (sideSeg L q (.inr (s, e))).length = n := by omega
            simp only [e1]
            exact hnp)
        omega

end ShortestPlanarDisjoint.Main.Dev.P52
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.P52

theorem len_filter {n : ℕ} (O : Fin n → Prop) [DecidablePred O] :
    ((List.finRange n).filter fun j => decide (O j)).length = (Finset.univ.filter O).card := by
  rw [Fin.univ_def]
  simp [Finset.filter, Finset.card]

theorem monotone_eq {n : ℕ} (O1 O2 : Fin n → Prop) [DecidablePred O1] [DecidablePred O2]
    (up1 : ∀ i j, i < j → O1 i → O1 j) (up2 : ∀ i j, i < j → O2 i → O2 j)
    (h : ((List.finRange n).filter fun j => decide (O1 j)).length =
      ((List.finRange n).filter fun j => decide (O2 j)).length) : ∀ i, O1 i ↔ O2 i := by
  rw [len_filter, len_filter] at h
  have sub : ∀ (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i j, i < j → Q i → Q j) → (∀ i j, i < j → P i → P j) → (∃ x, P x ∧ ¬ Q x) →
      Finset.univ.filter Q ⊆ Finset.univ.filter P := by
    intro P Q _ _ upQ upP ⟨x, hx, hnx⟩ y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases lt_trichotomy y x with h | h | h
    · exact absurd (upQ y x h hy) hnx
    · subst h; exact hx
    · exact upP x y h hx
  intro i
  by_cases h1 : O1 i <;> by_cases h2 : O2 i
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exfalso
    have := Finset.eq_of_subset_of_card_le (sub O1 O2 up2 up1 ⟨i, h1, h2⟩) h.le
    have hi : i ∈ Finset.univ.filter O1 := by simp [h1]
    rw [← this] at hi
    simp [h2] at hi
  · exfalso
    have := Finset.eq_of_subset_of_card_le (sub O2 O1 up1 up2 ⟨i, h2, h1⟩) h.ge
    have hi : i ∈ Finset.univ.filter O2 := by simp [h2]
    rw [← this] at hi
    simp [h1] at hi
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

variable {k f r b : ℕ}

theorem rank_inj (L : DiskLayout k f r) (q : Fin r → ℕ) :
    Function.Injective (fun p : DiskEndpoint k r q => L.rank p) := by
  intro p p' h
  have hp := endpoints_complete L q p
  have hp' := endpoints_complete L q p'
  have := (List.idxOf_inj hp).1 h
  exact this

theorem closings {L : DiskLayout k f r} (D : DiskState L b) :
    D.ClosingsBeforeOpenings := by
  intro s e i j hij hi
  by_contra hj
  obtain ⟨a, hrank, hout⟩ := rank_side L D.q s e
  have hinj := rank_inj L D.q
  set p : DiskEndpoint k r D.q := .inr ⟨s, e, i⟩ with hp
  set u : DiskEndpoint k r D.q := .inr ⟨s, e, j⟩ with hu
  have rp : L.rank p = a + i.val := hrank i
  have ru : L.rank u = a + j.val := hrank j
  have hjl : j.val < D.q s := j.2
  have hij' : i.val < j.val := hij
  have mp := hout (D.mate p) (fun j' => D.no_return s e i j')
  have mu := hout (D.mate u) (fun j' => D.no_return s e j j')
  have hi' : L.rank p < L.rank (D.mate p) := hi
  have hj' : ¬ L.rank u < L.rank (D.mate u) := hj
  have hne : L.rank (D.mate u) ≠ L.rank u := fun h => D.no_fixed u (hinj h)
  have hj'' : L.rank (D.mate u) < L.rank u := by unfold DiskState.Opens at hj; omega
  have hmu : L.rank (D.mate u) < a := by omega
  have hmp : a + D.q s ≤ L.rank (D.mate p) := by omega
  have := D.noncrossing (D.mate u) p (by rw [D.involutive u]; exact hj'')
    (by exact hi')
  apply this
  rw [D.involutive u]
  refine ⟨by omega, by omega, by omega⟩

end ShortestPlanarDisjoint.Main.Dev.P52
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.P52

variable {k f r b : ℕ}

theorem flat_inj : ∀ (n : ℕ) (a b a' b' : Fin n → ℕ) (Y Y' : List ℕ),
    (List.ofFn fun s : Fin n => [a s, b s]).flatten ++ Y =
      (List.ofFn fun s : Fin n => [a' s, b' s]).flatten ++ Y' →
    a = a' ∧ b = b' ∧ Y = Y' := by
  intro n
  induction n with
  | zero => intro a b a' b' Y Y' h; simp at h; exact ⟨funext (fun i => i.elim0), funext (fun i => i.elim0), h⟩
  | succ n ih =>
    intro a b a' b' Y Y' h
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨e1, e2, e3⟩ := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => a' i.succ)
      (fun i => b' i.succ) Y Y' (by simpa using h3)
    refine ⟨?_, ?_, e3⟩
    · funext i; refine Fin.cases h1 (fun j => ?_) i; exact congrFun e1 j
    · funext i; refine Fin.cases h2 (fun j => ?_) i; exact congrFun e2 j

theorem code_eq {L : DiskLayout k f r} (D1 D2 : DiskState L b)
    (h : D1.stackCode = D2.stackCode) :
    D1.q = D2.q ∧ (∀ s e, D1.sideOpenCount s e = D2.sideOpenCount s e) ∧
      ∀ i, (D1.Opens (.inl i) ↔ D2.Opens (.inl i)) := by
  unfold DiskState.stackCode at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  have hq : List.ofFn D1.q = List.ofFn D2.q := by
    have := congrArg (List.take r) h1
    rwa [List.take_left' (by simp), List.take_left' (by simp)] at this
  have hq' : D1.q = D2.q := List.ofFn_inj.1 hq
  have h3 := List.append_cancel_left (hq ▸ h1 : List.ofFn D2.q ++ _ = List.ofFn D2.q ++ _)
  obtain ⟨ha, hb, -⟩ := flat_inj r _ _ _ _ [] [] (by simpa using h3)
  have h4 := List.ofFn_inj.1 h2
  refine ⟨hq', fun s e => ?_, fun i => ?_⟩
  · cases e
    · exact congrFun ha s
    · exact congrFun hb s
  · have := congrFun h4 i
    by_cases c1 : D1.Opens (.inl i) <;> by_cases c2 : D2.Opens (.inl i) <;> simp_all

end ShortestPlanarDisjoint.Main.Dev.P52
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main

theorem chk_lemma_5_2 {k f r b : ℕ} (L : DiskLayout k f r) (hb : 1 ≤ b) :
    (∀ D : DiskState L b, D.ClosingsBeforeOpenings) ∧
      Function.Injective (fun D : DiskState L b => D.stackCode) := by
  refine ⟨fun D => Dev.P52.closings D, ?_⟩
  intro D1 D2 h
  obtain ⟨hq, hcnt, hterm⟩ := Dev.P52.code_eq D1 D2 h
  have c1 := Dev.P52.closings D1
  have c2 := Dev.P52.closings D2
  obtain ⟨q1, bud1, m1, inv1, nf1, nc1, nr1⟩ := D1
  obtain ⟨q2, bud2, m2, inv2, nf2, nc2, nr2⟩ := D2
  dsimp only at hq
  subst hq
  have hopen : ∀ p : DiskEndpoint k r q1, L.rank p < L.rank (m1 p) ↔ L.rank p < L.rank (m2 p) := by
    intro p
    cases p with
    | inl i => exact hterm i
    | inr x =>
      obtain ⟨s, e, j⟩ := x
      refine Dev.P52.monotone_eq (fun j : Fin (q1 s) => L.rank (.inr ⟨s, e, j⟩ : DiskEndpoint k r q1) < L.rank (m1 (.inr ⟨s, e, j⟩)))
        (fun j : Fin (q1 s) => L.rank (.inr ⟨s, e, j⟩ : DiskEndpoint k r q1) < L.rank (m2 (.inr ⟨s, e, j⟩)))
        (fun i j hij => c1 s e i j hij) (fun i j hij => c2 s e i j hij) (hcnt s e) j
  have := Dev.P52.uniq (fun p : DiskEndpoint k r q1 => L.rank p) (Dev.P52.rank_inj L q1) m1 m2 inv1 inv2
    nf1 nf2 nc1 nc2 hopen
  have hm : m1 = m2 := Equiv.ext (congrFun this)
  subst hm
  rfl

end ShortestPlanarDisjoint.Main
end

theorem solution : type_of% @ShortestPlanarDisjoint.Main.chk_lemma_5_2 := @ShortestPlanarDisjoint.Main.chk_lemma_5_2
