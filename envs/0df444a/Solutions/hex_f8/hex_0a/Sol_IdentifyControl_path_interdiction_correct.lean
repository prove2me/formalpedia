-- Prove2me | solution 1 for IdentifyControl.path_interdiction_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:06:04.563136+00:00
-- url     : https://prove2.me/submissions/f8c4890e-54e8-43dd-bee1-1170bf66052c

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies

set_option autoImplicit false

-- ===== Solutions/IC46A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A walk from `u` to `w` given by its list of arcs. -/
def IsWalk (G : Digraph V E) : V → V → List E → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.tail a = u ∧ IsWalk G (G.head a) w l

variable (G : Digraph V E)

@[simp] lemma isWalk_nil {u w : V} : IsWalk G u w [] ↔ u = w := Iff.rfl

@[simp] lemma isWalk_cons {u w : V} {a : E} {l : List E} :
    IsWalk G u w (a :: l) ↔ G.tail a = u ∧ IsWalk G (G.head a) w l := Iff.rfl

lemma isWalk_append {u w : V} {l₁ l₂ : List E} :
    IsWalk G u w (l₁ ++ l₂) ↔ ∃ x, IsWalk G u x l₁ ∧ IsWalk G x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨h1, x, h2, h3⟩

lemma IsWalk.append {u x w : V} {l₁ l₂ : List E} (h₁ : IsWalk G u x l₁) (h₂ : IsWalk G x w l₂) :
    IsWalk G u w (l₁ ++ l₂) := (isWalk_append G).2 ⟨x, h₁, h₂⟩

lemma isWalk_single {a : E} : IsWalk G (G.tail a) (G.head a) [a] := by simp

/-- reachability -/
def Reach (u w : V) : Prop := ∃ l, IsWalk G u w l

lemma Reach.refl (u : V) : Reach G u u := ⟨[], rfl⟩

lemma Reach.trans {u v w : V} (h₁ : Reach G u v) (h₂ : Reach G v w) : Reach G u w := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂; exact ⟨_, h₁.append G h₂⟩

lemma Reach.arc (a : E) : Reach G (G.tail a) (G.head a) := ⟨[a], isWalk_single G⟩

lemma IsWalk.reach_of_mem {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l) :
    Reach G u (G.tail a) ∧ Reach G (G.head a) w := by
  induction l generalizing u with
  | nil => simp at ha
  | cons b l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.1 ▸ Reach.refl G _, ⟨l, h.2⟩⟩
    · obtain ⟨h1, h2⟩ := ih h.2 ha
      exact ⟨(h.1 ▸ Reach.arc G b).trans G h1, h2⟩

lemma IsWalk.start_eq {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    ∃ a l', l = a :: l' ∧ G.tail a = u := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l' => exact ⟨a, l', rfl, h.1⟩

lemma IsWalk.take_get {u w : V} {l : List E} (h : IsWalk G u w l) (j : ℕ) (hj : j < l.length) :
    IsWalk G u (G.tail l[j]) (l.take j) := by
  induction l generalizing u j with
  | nil => simp at hj
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases j with
    | zero => simp [h.1]
    | succ j =>
      simp only [List.take_succ_cons, isWalk_cons, List.getElem_cons_succ]
      exact ⟨h.1, ih h.2 j (by simpa using hj)⟩

lemma IsWalk.drop_get {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    IsWalk G (G.tail l[i]) w (l.drop i) := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero => simp [h.1, h.2]
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.chain {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i + 1 < l.length) :
    G.head l[i] = G.tail l[i + 1] := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l' => simp [h.2.1]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.last {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    G.head (l.getLast hl) = w := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases l with
    | nil => simpa using h.2
    | cons b l' => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

lemma IsWalk.tail_first {u w : V} {l : List E} (h : IsWalk G u w l) (hl : 0 < l.length) :
    G.tail l[0] = u := by
  cases l with
  | nil => simp at hl
  | cons a l => exact h.1

/-- A closed nonempty walk whose tails are pairwise distinct is a directed cycle. -/
lemma cycle_of_closed_nodup {u : V} {l : List E} (h : IsWalk G u u l) (hl : l ≠ [])
    (hnd : (l.map G.tail).Nodup) : G.IsDirectedCycle l.toFinset := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨l.length, by simp⟩
  refine ⟨m, fun i => G.tail (l[i.val]'(by omega)), fun i => l[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i j hij
    simp only at hij
    have := (List.Nodup.getElem_inj_iff hnd (i := i.val) (j := j.val)
      (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using hij)
    exact Fin.ext this
  · intro i
    refine ⟨rfl, ?_⟩
    by_cases hi : i.val + 1 < m + 1
    · have hv : ((i + 1 : Fin (m+1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      simp only [hv]
      exact h.chain G i.val (by omega)
    · have hi' : i.val = m := by omega
      have hv : ((i + 1 : Fin (m+1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi']
      simp only [hv]
      rw [h.tail_first G (by omega)]
      have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simpa [hm, hi'] using this
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

/-- In a DAG there is no closed nonempty walk. -/
lemma closed_walk_nil (hG : G.IsDAG) : ∀ (n : ℕ) {u : V} {l : List E}, l.length = n →
    IsWalk G u u l → l = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u l hn h
  by_contra hl
  by_cases hnd : (l.map G.tail).Nodup
  · exact hG _ (cycle_of_closed_nodup G h hl hnd)
  · rw [List.nodup_iff_injective_get] at hnd
    simp only [Function.Injective, not_forall] at hnd
    obtain ⟨i, j, hij, hne⟩ := hnd
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    -- wlog i < j
    have key : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
        G.tail l[i] = G.tail l[j] → False := by
      intro i j hi hj hij' heq
      have hw := (h.take_get G j hj)
      have hw2 := hw.drop_get G i (by simp; omega)
      simp only [List.getElem_take] at hw2
      rw [heq] at hw2
      have hlen : ((l.take j).drop i).length = j - i := by simp; omega
      have := ih (j - i) (by omega) (hlen.trans rfl) hw2
      have : ((l.take j).drop i).length = 0 := by rw [this]; rfl
      omega
    have hi := i.2; have hj := j.2
    simp only [List.length_map] at hi hj
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact key i j hi hj h1 hij
    · exact hne (Fin.ext h1)
    · exact key j i hj hi h1 hij.symm

lemma not_reach_of_arc (hG : G.IsDAG) (a : E) : ¬ Reach G (G.head a) (G.tail a) := by
  rintro ⟨l, hl⟩
  have := closed_walk_nil G hG _ rfl (show IsWalk G (G.tail a) (G.tail a) (a :: l) from ⟨rfl, hl⟩)
  simp at this

/-- A potential strictly increasing along arcs. -/
noncomputable def psi (v : V) : ℕ := by
  classical exact (Finset.univ.filter (fun u => Reach G u v)).card

lemma psi_mono {v w : V} (h : Reach G v w) : psi G v ≤ psi G w := by
  classical
  unfold psi
  apply Finset.card_le_card
  intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hu; exact hu.trans G h

lemma psi_lt_arc (hG : G.IsDAG) (a : E) : psi G (G.tail a) < psi G (G.head a) := by
  classical
  unfold psi
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨G.head a, by simp [Reach.refl], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_reach_of_arc G hG a
  · intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hu; exact hu.trans G (Reach.arc G a)

lemma psi_lt_of_walk (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    psi G u < psi G w := by
  obtain ⟨a, l', rfl, ha⟩ := h.start_eq G hl
  rw [← ha]
  exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G ⟨l', h.2⟩)

lemma psi_le_of_reach {u w : V} (h : Reach G u w) : psi G u ≤ psi G w := psi_mono G h

lemma reach_antisymm (hG : G.IsDAG) {u w : V} (h1 : Reach G u w) (h2 : Reach G w u) : u = w := by
  obtain ⟨l, hl⟩ := h1
  by_cases hnil : l = []
  · subst hnil; exact hl
  · have := psi_lt_of_walk G hG hl hnil
    have := psi_le_of_reach G h2
    omega

/-- vertex list of a walk from `u` -/
def verts (u : V) (l : List E) : List V := u :: l.map G.head

lemma IsWalk.pairwise_psi (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Pairwise (fun x y => psi G x < psi G y) := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have ih' := ih h.2
    simp only [verts, List.map_cons] at ih' ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih'⟩
    intro y hy
    rw [← h.1]
    have hreach : Reach G (G.head a) y := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Reach.refl G _
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact (h.2.reach_of_mem G hb).1.trans G (Reach.arc G b)
    exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G hreach)

lemma IsWalk.verts_nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Nodup := by
  have := h.pairwise_psi G hG
  exact this.imp (fun hxy => by intro heq; rw [heq] at hxy; exact lt_irrefl _ hxy)

lemma IsWalk.nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) : l.Nodup := by
  have := h.verts_nodup G hG
  simp only [verts, List.nodup_cons] at this
  exact List.Nodup.of_map _ this.2

lemma IsWalk.getElem_verts {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    G.tail l[i] = (verts G u l)[i]'(by simp [verts]; omega) := by
  cases i with
  | zero => simp [verts, h.tail_first G hi]
  | succ i =>
    simp only [verts, List.getElem_cons_succ, List.getElem_map]
    exact (h.chain G i hi).symm

lemma IsWalk.isPath (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    G.IsPath u w l.toFinset := by
  have hnd := h.verts_nodup G hG
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma isWalk_ofFn : ∀ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) →
    IsWalk G (v 0) (v (Fin.last m)) (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro v a _; simp
  | succ m ih =>
    intro v a ha
    rw [List.ofFn_succ, isWalk_cons]
    refine ⟨(ha 0).1, ?_⟩
    have := ih (fun i => v i.succ) (fun i => a i.succ) (fun i => by
      refine ⟨?_, (ha i.succ).2⟩
      rw [(ha i.succ).1]; rfl)
    rw [(ha 0).2]
    simpa using this

lemma IsPath.walk {u w : V} {P : Finset E} (h : G.IsPath u w P) :
    ∃ l, IsWalk G u w l ∧ l.toFinset = P := by
  obtain ⟨m, v, a, _, hv0, hvl, ha, rfl⟩ := h
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
  · ext e; simp [List.mem_ofFn]

end IC46

end

-- ===== Solutions/IC411A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC411

open IC46

section general

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

lemma isPath_of_walk {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    G.IsPath u w l.toFinset := by
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma isPath_iff {u w : V} {P : Finset E} :
    G.IsPath u w P ↔ ∃ l, IsWalk G u w l ∧ (verts G u l).Nodup ∧ l.toFinset = P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨List.ofFn a, ?_, ?_, ?_⟩
    · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
    · have : verts G u (List.ofFn a) = List.ofFn v := by
        rw [List.ofFn_succ, verts, List.map_ofFn, hv0]
        congr 1
        congr 1
        funext i
        simp [Function.comp, (ha i).2]
      rw [this]; exact List.nodup_ofFn.mpr hinj
    · ext e; simp [List.mem_ofFn]
  · rintro ⟨l, hw, hnd, rfl⟩; exact isPath_of_walk G hw hnd

/-- identifying sets for `X^path`, phrased with arc sets -/
def Ident (s t : V) (S : Finset E) : Prop :=
  ∀ P Q, G.IsPath s t P → G.IsPath s t Q → P ≠ Q → ∃ e ∈ S, ¬ (e ∈ P ↔ e ∈ Q)

lemma indicator_ne_iff (P Q : Finset E) (e : E) :
    Digraph.indicator P e ≠ Digraph.indicator Q e ↔ ¬ (e ∈ P ↔ e ∈ Q) := by
  unfold Digraph.indicator
  by_cases hP : e ∈ P <;> by_cases hQ : e ∈ Q <;> simp [hP, hQ]

lemma indicator_inj {P Q : Finset E} (h : Digraph.indicator P = Digraph.indicator Q) : P = Q := by
  ext e
  have := (indicator_ne_iff P Q e).not.1 (by rw [h]; simp)
  tauto

lemma ident_iff (s t : V) (S : Finset E) : IsIdentifying (G.Xpath s t) S ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (indicator_inj h'))
    exact ⟨e, he, (indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (indicator_ne_iff P Q e).2 hx⟩

section transport

variable {E₂ : Type} [DecidableEq E₂] (G₂ : Digraph V E₂) (f : E ≃ E₂)
  (ht : ∀ x, G₂.tail (f x) = G.tail x) (hh : ∀ x, G₂.head (f x) = G.head x)
include ht hh

lemma isPath_map {u w : V} {P : Finset E} :
    G₂.IsPath u w (P.map f.toEmbedding) ↔ G.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, v, fun i => f.symm (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i
      have h1 := ht (f.symm (a i)); have h2 := hh (f.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]; exact ha i
    · ext e
      have := congrArg (fun F => f e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, v, fun i => f (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i; rw [ht, hh]; exact ha i
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma ident_map (s t : V) (S : Finset E) :
    Ident G₂ s t (S.map f.toEmbedding) ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map f.toEmbedding) (Q.map f.toEmbedding)
      ((isPath_map G G₂ f ht hh).2 hP) ((isPath_map G G₂ f ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    have eP : P₂ = (P₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    have eQ : Q₂ = (Q₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    rw [eP] at hP; rw [eQ] at hQ
    obtain ⟨e, he, hx⟩ := h _ _ ((isPath_map G G₂ f ht hh).1 hP) ((isPath_map G G₂ f ht hh).1 hQ)
      (fun h' => hne (by rw [eP, eQ, h']))
    refine ⟨f e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end transport

/-! Local structure of a walk with distinct vertices. -/

lemma walk_tails {u w : V} {l : List E} (h : IsWalk G u w l) :
    l.map G.tail = (verts G u l).dropLast := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have := ih h.2
    show G.tail a :: l.map G.tail = (u :: (G.head a :: l.map G.head)).dropLast
    rw [List.dropLast_cons_of_ne_nil (by simp), this, h.1]
    rfl

lemma uniq_tail {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.tail a = G.tail b) : a = b := by
  have : (l.map G.tail).Nodup := by
    rw [walk_tails G h]; exact hnd.sublist (List.dropLast_sublist _)
  exact List.inj_on_of_nodup_map this ha hb hab

lemma uniq_head {u : V} {l : List E} (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.head a = G.head b) : a = b := by
  have : (l.map G.head).Nodup := by
    simp only [verts, List.nodup_cons] at hnd; exact hnd.2
  exact List.inj_on_of_nodup_map this ha hb hab

lemma succ_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hw : G.head a ≠ w) : ∃ b ∈ l, G.tail b = G.head a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · cases l with
      | nil => exact absurd h.2 hw
      | cons d l =>
        rw [isWalk_cons] at h
        exact ⟨d, by simp, h.2.1⟩
    · obtain ⟨b, hb, hb'⟩ := ih h.2 ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma pred_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hu : G.tail a ≠ u) : ∃ b ∈ l, G.head b = G.tail a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact absurd h.1 hu
    · by_cases hc : G.tail a = G.head c
      · exact ⟨c, by simp, hc.symm⟩
      · obtain ⟨b, hb, hb'⟩ := ih h.2 ha hc
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma noLoop {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    ∀ a ∈ l, G.tail a ≠ G.head a := by
  induction l generalizing u with
  | nil => simp
  | cons c l ih =>
    rw [isWalk_cons] at h
    have hnd' : (u :: verts G (G.head c) l).Nodup := hnd
    rw [List.nodup_cons] at hnd'
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h.1]; intro h'; apply hnd'.1; rw [h']; simp [verts]
    · exact ih h.2 hnd'.2 a ha

end general

/-! ## The bundle gadget -/

section bundle

variable (I : CompletionInst)

/-- an original node of `D` inside `D'` -/
def gι (v : Fin I.G.n) : Fin (I.G.n + 2 * I.G.arcs.length) := Fin.castAdd _ v
/-- the node `u_j` -/
def gU (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val, by have := j.isLt; omega⟩
/-- the node `v_j` -/
def gW (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val + 1, by have := j.isLt; omega⟩

/-- `D'` with arcs indexed by `Fin m × Fin 5` -/
def H : Digraph (Fin (I.G.n + 2 * I.G.arcs.length)) (Fin I.G.arcs.length × Fin 5) :=
  ⟨fun x => (bundleArc I.G I.Ebar x.1 x.2).1, fun x => (bundleArc I.G I.Ebar x.1 x.2).2⟩

/-- `D` -/
abbrev D := I.G.toDigraph

variable {I}

@[simp] lemma gι_inj {v v' : Fin I.G.n} : gι I v = gι I v' ↔ v = v' := by
  simp [gι, Fin.ext_iff]
@[simp] lemma gU_inj {j j' : Fin I.G.arcs.length} : gU I j = gU I j' ↔ j = j' := by
  simp [gU, Fin.ext_iff]
@[simp] lemma gW_inj {j j' : Fin I.G.arcs.length} : gW I j = gW I j' ↔ j = j' := by
  simp [gW, Fin.ext_iff]
@[simp] lemma gι_ne_gU {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gU I j := by
  simp only [gι, gU, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gU_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gU I j ≠ gι I v :=
  fun h => gι_ne_gU h.symm
@[simp] lemma gι_ne_gW {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gW I j := by
  simp only [gι, gW, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gW_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gW I j ≠ gι I v :=
  fun h => gι_ne_gW h.symm
@[simp] lemma gU_ne_gW {j j' : Fin I.G.arcs.length} : gU I j ≠ gW I j' := by
  simp only [gU, gW, ne_eq, Fin.ext_iff]; omega
@[simp] lemma gW_ne_gU {j j' : Fin I.G.arcs.length} : gW I j ≠ gU I j' :=
  fun h => gU_ne_gW h.symm

lemma H_tail_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = ![gι I ((D I).tail j), gι I ((D I).tail j), gU I j, gU I j, gW I j] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_head_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = ![gU I j, gW I j, gW I j, gι I ((D I).head j), gι I ((D I).head j)] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_tail_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = if r = 0 then gι I ((D I).tail j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

lemma H_head_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = if r = 0 then gι I ((D I).head j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

/-- the partial inverse of `gι` -/
def ιinv (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Option (Fin I.G.n) :=
  if h : x.val < I.G.n then some ⟨x.val, h⟩ else none

@[simp] lemma ιinv_gι (v : Fin I.G.n) : ιinv (gι I v) = some v := by
  simp [ιinv, gι]
@[simp] lemma ιinv_gU (j : Fin I.G.arcs.length) : ιinv (gU I j) = none := by
  simp [ιinv, gU]
@[simp] lemma ιinv_gW (j : Fin I.G.arcs.length) : ιinv (gW I j) = none := by
  have : ¬ (I.G.n + 2 * j.val + 1 < I.G.n) := by omega
  simp [ιinv, gW, this]

/-- the node of `D` that a node of `D'` hangs from -/
def orig (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Fin I.G.n :=
  if h : x.val < I.G.n then ⟨x.val, h⟩
  else (D I).tail ⟨(x.val - I.G.n) / 2, by have := x.isLt; omega⟩

@[simp] lemma orig_gι (v : Fin I.G.n) : orig (gι I v) = v := by simp [orig, gι]
@[simp] lemma orig_gU (j : Fin I.G.arcs.length) : orig (gU I j) = (D I).tail j := by
  have : ¬ (gU I j).val < I.G.n := by simp [gU]
  have h2 : ((gU I j).val - I.G.n) / 2 = j.val := by simp [gU]
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2
@[simp] lemma orig_gW (j : Fin I.G.arcs.length) : orig (gW I j) = (D I).tail j := by
  have : ¬ (gW I j).val < I.G.n := by simp only [gW]; omega
  have h2 : ((gW I j).val - I.G.n) / 2 = j.val := by
    show (I.G.n + 2 * j.val + 1 - I.G.n) / 2 = j.val; omega
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2

/-- the arc of `D` emitted when the walk in `D'` re-enters an original node -/
def emit (a : Fin I.G.arcs.length × Fin 5) : Option (Fin I.G.arcs.length) :=
  if (a.1 ∈ I.Ebar ∧ (a.2 = 3 ∨ a.2 = 4)) ∨ (a.1 ∉ I.Ebar ∧ a.2 = 0) then some a.1 else none

/-- the projection of a walk of `D'` to `D` -/
def proj (l : List (Fin I.G.arcs.length × Fin 5)) : List (Fin I.G.arcs.length) := l.filterMap emit

lemma emit_head (a : Fin I.G.arcs.length × Fin 5) :
    ιinv ((H I).head a) = (emit a).map (D I).head := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj]; fin_cases r <;> simp [emit, hj]
  · rw [H_head_out hj]; fin_cases r <;> simp [emit, hj]

lemma emit_none (a : Fin I.G.arcs.length × Fin 5) (hloop : (H I).tail a ≠ (H I).head a)
    (he : emit a = none) : orig ((H I).head a) = orig ((H I).tail a) := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]; rw [H_head_in hj, H_tail_in hj] at hloop
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]; rw [H_head_out hj, H_tail_out hj] at hloop
    fin_cases r <;> simp_all [emit]

lemma emit_some (a : Fin I.G.arcs.length × Fin 5) (j : Fin I.G.arcs.length) (he : emit a = some j) :
    (D I).tail j = orig ((H I).tail a) ∧ (D I).head j = orig ((H I).head a) := by
  obtain ⟨j', r⟩ := a
  have hj' : j' = j := by
    unfold emit at he; split_ifs at he; simpa using he
  subst hj'
  by_cases hj : j' ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]
    fin_cases r <;> simp_all [emit]

lemma mem_proj (l : List (Fin I.G.arcs.length × Fin 5)) (j : Fin I.G.arcs.length) :
    j ∈ proj l ↔ (j ∈ I.Ebar ∧ ((j, 3) ∈ l ∨ (j, 4) ∈ l)) ∨ (j ∉ I.Ebar ∧ (j, 0) ∈ l) := by
  simp only [proj, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', r⟩, hm, he⟩
    unfold emit at he
    split_ifs at he with hc
    simp only [Option.some.injEq] at he
    subst he
    rcases hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · subst h2; exact Or.inl ⟨h1, Or.inl hm⟩
    · subst h2; exact Or.inl ⟨h1, Or.inr hm⟩
    · subst h2; exact Or.inr ⟨h1, hm⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩

lemma proj_walk : ∀ (l : List (Fin I.G.arcs.length × Fin 5)) (x : Fin (I.G.n + 2 * I.G.arcs.length))
    (w : Fin I.G.n), IsWalk (H I) x (gι I w) l → (∀ a ∈ l, (H I).tail a ≠ (H I).head a) →
    IsWalk (D I) (orig x) w (proj l) := by
  intro l
  induction l with
  | nil => intro x w h _; simp only [isWalk_nil] at h; subst h; simp [proj]
  | cons a l ih =>
    intro x w h hl
    rw [isWalk_cons] at h
    have ih' := ih _ w h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [proj, List.filterMap_cons]
    cases he : emit a with
    | none =>
      rw [emit_none a (hl a (by simp)) he, h.1] at ih'; exact ih'
    | some j =>
      obtain ⟨h1, h2⟩ := emit_some a j he
      rw [isWalk_cons]
      refine ⟨by rw [h1, h.1], ?_⟩
      rw [h2]; exact ih'

lemma verts_proj (l : List (Fin I.G.arcs.length × Fin 5)) (s : Fin I.G.n) :
    verts (D I) s (proj l) = (verts (H I) (gι I s) l).filterMap ιinv := by
  simp only [verts, List.filterMap_cons, ιinv_gι, List.filterMap_map, proj]
  congr 1
  rw [List.map_filterMap]
  congr 1
  funext a
  simp [Function.comp, emit_head]

lemma proj_path {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup) :
    (D I).IsPath s t (proj l).toFinset := by
  apply isPath_of_walk
  · have := proj_walk l _ t h (noLoop (H I) h hnd)
    simpa using this
  · rw [verts_proj]
    refine hnd.filterMap ?_
    intro a a' b ha ha'
    simp only [ιinv, Option.mem_def] at ha ha'
    split_ifs at ha ha'
    simp only [Option.some.injEq] at ha ha'
    have e1 := congrArg Fin.val ha
    have e2 := congrArg Fin.val ha'
    simp only at e1 e2
    exact Fin.ext (by omega)

/-- arcs of `D'` with a given tail/head -/
lemma tail_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gU I j) : b = (j, 2) ∨ b = (j, 3) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gU I j) : b = (j, 0) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

lemma tail_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gW I j) : b = (j, 4) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gW I j) : b = (j, 1) ∨ b = (j, 2) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

/-- Inside a path of `D'`, the gadget `B_j` (`j ∈ Ē`) is traversed along one of the three
`u`-`v`-routes or not at all; the route is determined by the arcs `(u, u_j)` and `(v_j, v)`. -/
lemma gadget_det {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup)
    {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) :
    ((j, 1) ∈ l ↔ (j, 0) ∉ l ∧ (j, 4) ∈ l) ∧ ((j, 2) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∈ l) ∧
      ((j, 3) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∉ l) := by
  have T := H_tail_in hj
  have Hd := H_head_in hj
  have f1 : ¬ ((j, 0) ∈ l ∧ (j, 1) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f2 : ¬ ((j, 3) ∈ l ∧ (j, 4) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have f3 : ¬ ((j, 2) ∈ l ∧ (j, 3) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f4 : ¬ ((j, 1) ∈ l ∧ (j, 2) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have e1 : (j, 0) ∈ l → (j, 2) ∈ l ∨ (j, 3) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rcases tail_eq_U hj hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  have e2 : (j, 2) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e3 : (j, 2) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e4 : (j, 1) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e5 : (j, 3) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e6 : (j, 4) ∈ l → (j, 1) ∈ l ∨ (j, 2) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rcases head_eq_W hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  refine ⟨⟨fun p1 => ⟨fun p0 => f1 ⟨p0, p1⟩, e4 p1⟩, fun ⟨np0, p4⟩ => ?_⟩,
    ⟨fun p2 => ⟨e2 p2, e3 p2⟩, fun ⟨p0, p4⟩ => ?_⟩,
    ⟨fun p3 => ⟨e5 p3, fun p4 => f2 ⟨p3, p4⟩⟩, fun ⟨p0, np4⟩ => ?_⟩⟩
  · rcases e6 p4 with p1 | p2
    · exact p1
    · exact absurd (e2 p2) np0
  · rcases e1 p0 with p2 | p3
    · exact p2
    · exact absurd ⟨p3, p4⟩ f2
  · rcases e1 p0 with p2 | p3
    · exact absurd (e3 p2) np4
    · exact p3

end bundle

end IC411

end

-- ===== Solutions/ICT0.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace ICT

open IC46 IC411

section loc

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

/-- Local description of an `s`-`t`-path (for `s ≠ t`): unique in/out arcs, the right
behaviour at the end points, successor/predecessor closure, and a strictly increasing
potential (no cycle). -/
structure Loc (s t : V) (P : Finset E) : Prop where
  ne : s ≠ t
  ut : ∀ a ∈ P, ∀ b ∈ P, G.tail a = G.tail b → a = b
  uh : ∀ a ∈ P, ∀ b ∈ P, G.head a = G.head b → a = b
  st : ∃ a ∈ P, G.tail a = s
  nh : ∀ a ∈ P, G.head a ≠ s
  nt : ∀ a ∈ P, G.tail a ≠ t
  succ : ∀ a ∈ P, G.head a ≠ t → ∃ b ∈ P, G.tail b = G.head a
  pred : ∀ a ∈ P, G.tail a ≠ s → ∃ b ∈ P, G.head b = G.tail a
  pot : ∃ π : V → ℕ, ∀ a ∈ P, π (G.tail a) < π (G.head a)

lemma loc_of_isPath {s t : V} {P : Finset E} (hst : s ≠ t) (h : G.IsPath s t P) :
    Loc G s t P := by
  obtain ⟨l, hw, hnd, rfl⟩ := (isPath_iff G).1 h
  have hl : l ≠ [] := by
    rintro rfl; exact hst hw
  have hlen : (verts G s l).length = l.length + 1 := by simp [verts]
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact uniq_tail G hw hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · intro a ha b hb hab
    exact uniq_head G hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨a, by simp, hw.1⟩
  · intro a ha hs
    have h1 : (verts G s l).Nodup := hnd
    simp only [verts, List.nodup_cons] at h1
    apply h1.1
    rw [← hs]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
  · intro a ha htl
    have h1 := walk_tails G hw
    have hlast : (verts G s l).getLast (by simp [verts]) = t := by
      have := hw.last G hl
      simp only [verts]
      rw [List.getLast_cons (by simpa using hl), List.getLast_map]
      exact this
    have hsplit := List.dropLast_append_getLast (l := verts G s l) (by simp [verts])
    have hnd2 := hnd
    rw [← hsplit, hlast, List.nodup_append] at hnd2
    have hmem : t ∈ (verts G s l).dropLast := by
      rw [← h1, ← htl]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
    exact hnd2.2.2 t hmem t (by simp) rfl
  · intro a ha hat
    obtain ⟨b, hb, hb'⟩ := succ_arc G hw (List.mem_toFinset.1 ha) hat
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · intro a ha has
    obtain ⟨b, hb, hb'⟩ := pred_arc G hw (List.mem_toFinset.1 ha) has
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · refine ⟨fun v => (verts G s l).idxOf v, ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 ha)
    have h1 := hw.getElem_verts G i hi
    have h2 : G.head l[i] = (verts G s l)[i + 1]'(by omega) := by
      simp [verts]
    show List.idxOf _ _ < List.idxOf _ _
    rw [h1, h2, hnd.idxOf_getElem, hnd.idxOf_getElem]
    omega

/-- Following successors from a node yields a walk to `t` inside `P`. -/
lemma walk_to_t {s t : V} {P : Finset E} (h : Loc G s t P) (π : V → ℕ)
    (hπ : ∀ a ∈ P, π (G.tail a) < π (G.head a)) :
    ∀ (n : ℕ) (x : V), (P.filter (fun b => π x ≤ π (G.tail b))).card ≤ n →
      (x = s ∨ ∃ a ∈ P, G.head a = x) →
      ∃ l : List E, IsWalk G x t l ∧ (∀ b ∈ l, b ∈ P) ∧ ∀ v ∈ verts G x l, π x ≤ π v ∧
        (v ≠ x → π x < π v) := by
  intro n
  induction n with
  | zero =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    · exfalso
      obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
        rcases hxs with rfl | ⟨a, ha, rfl⟩
        · exact h.st
        · exact h.succ a ha hxt
      have : b ∈ P.filter (fun b => π x ≤ π (G.tail b)) := by
        simp [hb, hbx]
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hx)] at this
      simp at this
  | succ n ih =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
      rcases hxs with rfl | ⟨a, ha, rfl⟩
      · exact h.st
      · exact h.succ a ha hxt
    have hlt : π x < π (G.head b) := by rw [← hbx]; exact hπ b hb
    have hsub : P.filter (fun c => π (G.head b) ≤ π (G.tail c)) ⊂
        P.filter (fun c => π x ≤ π (G.tail c)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp [hb, hbx], ?_⟩
        simp only [Finset.mem_filter, not_and, not_le]
        intro _; rw [hbx]; exact hlt
      · intro c; simp only [Finset.mem_filter]
        rintro ⟨hc, hc'⟩; exact ⟨hc, by omega⟩
    have hcard := Finset.card_lt_card hsub
    obtain ⟨l, hw, hlP, hlv⟩ := ih (G.head b) (by omega) (Or.inr ⟨b, hb, rfl⟩)
    refine ⟨b :: l, ⟨hbx, hw⟩, ?_, ?_⟩
    · intro c hc; rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact hlP c hc
    · intro v hv
      simp only [verts, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have : v ∈ verts G (G.head b) l := by
          simp only [verts, List.mem_cons]; exact hv
        have := (hlv v this).1
        constructor <;> intros <;> omega

lemma isPath_of_loc {s t : V} {P : Finset E} (h : Loc G s t P) : G.IsPath s t P := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨l, hw, hlP, hlv⟩ := walk_to_t G h π hπ _ s le_rfl (Or.inl rfl)
  have hnd : (verts G s l).Nodup := by
    -- strictly increasing potential along the walk
    have key : ∀ (x : V) (l : List E), IsWalk G x t l → (∀ b ∈ l, b ∈ P) →
        (verts G x l).Nodup := by
      intro x l
      induction l generalizing x with
      | nil => intro _ _; simp [verts]
      | cons b l ih =>
        intro hw hP
        rw [isWalk_cons] at hw
        have ih' := ih (G.head b) hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hge : ∀ v ∈ verts G (G.head b) l, π (G.head b) ≤ π v := by
          -- potential increases along the walk inside `P`
          have aux : ∀ (y : V) (l : List E), IsWalk G y t l → (∀ c ∈ l, c ∈ P) →
              ∀ v ∈ verts G y l, π y ≤ π v := by
            intro y l
            induction l generalizing y with
            | nil => intro _ _ v hv; simp [verts] at hv; rw [hv]
            | cons c l ih2 =>
              intro hw2 hP2 v hv
              rw [isWalk_cons] at hw2
              simp only [verts, List.map_cons, List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact le_rfl
              · have h1 := ih2 (G.head c) hw2.2 (fun d hd => hP2 d (List.mem_cons_of_mem _ hd)) v
                  (by simp only [verts, List.mem_cons]; exact hv)
                have h2 := hπ c (hP2 c (by simp))
                rw [hw2.1] at h2
                omega
          exact aux _ l hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hlt : π x < π (G.head b) := by rw [← hw.1]; exact hπ b (hP b (by simp))
        show (x :: verts G (G.head b) l).Nodup
        rw [List.nodup_cons]
        refine ⟨fun hx => ?_, ih'⟩
        have := hge x hx; omega
    exact key s l hw hlP
  have hPl : P = l.toFinset := by
    apply le_antisymm
    · by_contra hne
      have hex : (P.filter (fun a => a ∉ l)).Nonempty := by
        rw [Finset.not_subset] at hne
        obtain ⟨a, ha, hal⟩ := hne
        exact ⟨a, by simp [ha, List.mem_toFinset.not.1 hal]⟩
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
      simp only [Finset.mem_filter] at ha hmin
      by_cases has : G.tail a = s
      · obtain ⟨c, l', rfl⟩ : ∃ c l', l = c :: l' := by
          cases l with
          | nil => exact absurd hw h.ne
          | cons c l' => exact ⟨c, l', rfl⟩
        have hc := hw.1
        have : a = c := h.ut a ha.1 c (hlP c (by simp)) (by rw [has, hc])
        exact ha.2 (by rw [this]; simp)
      · obtain ⟨b, hb, hbh⟩ := h.pred a ha.1 has
        have hbl : b ∈ l := by
          by_contra hbl
          have := hmin b ⟨hb, hbl⟩
          have h2 := hπ b hb
          rw [hbh] at h2; omega
        have hbt : G.head b ≠ t := by rw [hbh]; exact h.nt a ha.1
        obtain ⟨c, hc, hct⟩ := succ_arc G hw hbl hbt
        have : c = a := h.ut c (hlP c hc) a ha.1 (by rw [hct, hbh])
        exact ha.2 (this ▸ hc)
    · intro c hc; exact hlP c (List.mem_toFinset.1 hc)
  rw [hPl]
  exact isPath_of_walk G hw hnd

theorem isPath_iff_loc {s t : V} {P : Finset E} (hst : s ≠ t) :
    G.IsPath s t P ↔ Loc G s t P :=
  ⟨loc_of_isPath G hst, isPath_of_loc G⟩

/-- Two `s`-`t`-paths, one inside the other, are equal. -/
lemma loc_sub_eq {s t : V} {P Q : Finset E} (hQ : Loc G s t Q) (hP : Loc G s t P)
    (hsub : Q ⊆ P) : Q = P := by
  apply le_antisymm hsub
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ Q)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haQ⟩ := hne
    exact ⟨a, by simp [ha, haQ]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hQ.st
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbQ : b ∈ Q := by
      by_contra hbQ
      have := hmin b ⟨hb, hbQ⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hQ.succ b hbQ hbt
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

lemma path_sub_eq {s t : V} {P Q : Finset E} (hst : s ≠ t) (hQ : G.IsPath s t Q)
    (hP : G.IsPath s t P) (hsub : Q ⊆ P) : Q = P :=
  loc_sub_eq G (loc_of_isPath G hst hQ) (loc_of_isPath G hst hP) hsub


lemma Loc.en {s t : V} {P : Finset E} (h : Loc G s t P) : ∃ a ∈ P, G.head a = t := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨e0, he0, _⟩ := h.st
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image P (fun e => π (G.head e)) ⟨e0, he0⟩
  refine ⟨e, he, ?_⟩
  by_contra hne
  obtain ⟨f, hf, hft⟩ := h.succ e he hne
  have h1 := hmax f hf
  have h2 := hπ f hf
  rw [hft] at h2; omega

/-- A successor-closed subset of a path starting at `s` is the whole path. -/
lemma eq_of_closed {s t : V} {P N : Finset E} (hP : Loc G s t P) (hNP : N ⊆ P)
    (hst : ∃ x ∈ N, G.tail x = s) (hsucc : ∀ x ∈ N, G.head x ≠ t → ∃ y ∈ N, G.tail y = G.head x) :
    N = P := by
  apply le_antisymm hNP
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ N)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haN⟩ := hne
    exact ⟨a, by simp [ha, haN]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hst
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbN : b ∈ N := by
      by_contra hbN
      have := hmin b ⟨hb, hbN⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hsucc b hbN hbt
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

/-- A digraph with a strictly increasing potential is a DAG. -/
lemma isDAG_of_pot (π : V → ℕ) (hπ : ∀ a, π (G.tail a) < π (G.head a)) : G.IsDAG := by
  rintro C ⟨m, v, a, _, ha, _⟩
  have key : ∀ k : ℕ, (hk : k ≤ m) → π (v 0) + k ≤ π (v ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hπ (a ⟨k, by omega⟩)
      rw [(ha ⟨k, by omega⟩).1, (ha ⟨k, by omega⟩).2] at h2
      have : (⟨k, by omega⟩ : Fin (m + 1)) + 1 = ⟨k + 1, by omega⟩ := by
        ext; simp [Fin.val_add]; omega
      rw [this] at h2
      omega
  have h1 := key m le_rfl
  have h2 := hπ (a (Fin.last m))
  rw [(ha _).1, (ha _).2] at h2
  have : Fin.last m + 1 = 0 := by ext; simp [Fin.val_add]
  rw [this] at h2
  have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [this] at h1
  omega

end loc

section iso

variable {V₁ E₁ V₂ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = φ (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = φ (G₁.head x))
include ht hh

lemma isPath_iso {u w : V₁} {P : Finset E₁} :
    G₂.IsPath (φ u) (φ w) (P.map ψ.toEmbedding) ↔ G₁.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, fun i => φ.symm (v i), fun i => ψ.symm (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.symm.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i
      have h1 := ht (ψ.symm (a i)); have h2 := hh (ψ.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      refine ⟨?_, ?_⟩
      · apply φ.injective; rw [← h1, (ha i).1]; simp
      · apply φ.injective; rw [← h2, (ha i).2]; simp
    · ext e
      have := congrArg (fun F => ψ e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, fun i => φ (v i), fun i => ψ (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i; rw [ht, hh]; exact ⟨by rw [(ha i).1], by rw [(ha i).2]⟩
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma isPath_iso' {u w : V₁} {P : Finset E₂} :
    G₂.IsPath (φ u) (φ w) P ↔ G₁.IsPath u w (P.map ψ.symm.toEmbedding) := by
  rw [← isPath_iso G₁ G₂ φ ψ ht hh]
  congr!
  ext e; simp [Finset.mem_map_equiv]

lemma ident_iso (s t : V₁) (S : Finset E₁) :
    Ident G₂ (φ s) (φ t) (S.map ψ.toEmbedding) ↔ Ident G₁ s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map ψ.toEmbedding) (Q.map ψ.toEmbedding)
      ((isPath_iso G₁ G₂ φ ψ ht hh).2 hP) ((isPath_iso G₁ G₂ φ ψ ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    rw [isPath_iso' G₁ G₂ φ ψ ht hh] at hP hQ
    obtain ⟨e, he, hx⟩ := h _ _ hP hQ (fun h' => hne (by
      have := congrArg (fun F => F.map ψ.toEmbedding) h'
      simpa [Finset.map_map] using this))
    refine ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end iso

end ICT

end

-- ===== Solutions/ICC1a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction

/-! # Theorem C.1: basic facts about the digraph -/

namespace IC1

variable {n m ℓ : ℕ} {len : Fin ℓ → ℕ}

local notation "NN" => N1 n m ℓ len
local notation "AA" => A1 n m ℓ len

@[simp] lemma D1_tail (a : AA) : (D1 n m ℓ len).tail a = tl1 a := rfl
@[simp] lemma D1_head (a : AA) : (D1 n m ℓ len).head a = hd1 a := rfl

lemma jn_lt {k : ℕ} (h : k < n + m + ℓ) : (jn k : NN) = .J ⟨k, h⟩ := by simp [jn, h]

lemma jn_top : (jn (n + m + ℓ) : NN) = .t := by simp [jn]

lemma jn_inj {k k' : ℕ} (hk : k ≤ n + m + ℓ) (hk' : k' ≤ n + m + ℓ) (h : (jn k : NN) = jn k') :
    k = k' := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl <;> rcases Nat.lt_or_eq_of_le hk' with hk' | rfl
  · rw [jn_lt hk, jn_lt hk'] at h; simpa using h
  · rw [jn_lt hk, jn_top] at h; simp at h
  · rw [jn_lt hk', jn_top] at h; simp at h
  · rfl

lemma jn_ne_t {k : ℕ} (h : k < n + m + ℓ) : (jn k : NN) ≠ .t := by rw [jn_lt h]; simp
lemma jn_ne_s (k : ℕ) : (jn k : NN) ≠ .s := by unfold jn; split <;> simp
lemma jn_ne_X (k : ℕ) (i : Fin n) (q : Fin 4) : (jn k : NN) ≠ .X i q := by unfold jn; split <;> simp
lemma jn_ne_Y (k : ℕ) (i : Fin m) (b : Bool) : (jn k : NN) ≠ .Y i b := by unfold jn; split <;> simp
lemma jn_ne_W (k : ℕ) (j : Fin ℓ) (p : Fin (len j)) : (jn k : NN) ≠ .W j p := by
  unfold jn; split <;> simp

/-- a global potential: the digraph is acyclic -/
def pot : NN → ℕ
  | .s => 0
  | .t => 10 * (n + m + ℓ) + 1
  | .J k => 10 * k.val + 1
  | .X i q => 10 * i.val + 2 + q.val
  | .Y i _ => 10 * (n + i.val) + 2
  | .W j _ => 10 * (n + m + j.val) + 2

lemma pot_jn {k : ℕ} (hk : k ≤ n + m + ℓ) : pot (jn k : NN) = 10 * k + 1 := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · rw [jn_lt hk]; rfl
  · rw [jn_top]; rfl

lemma pot_lt (a : AA) : pot (tl1 a) < pot (hd1 a) := by
  rcases a with _ | ⟨i, a⟩ | ⟨i, a⟩ | ⟨j, p, out⟩
  · simp only [tl1, hd1]; rw [pot_jn (by omega)]; simp [pot]
  · have hi := i.isLt
    have h1 : pot (jn i.val : NN) = 10 * i.val + 1 := pot_jn (by omega)
    have h2 : pot (jn (i.val + 1) : NN) = 10 * (i.val + 1) + 1 := pot_jn (by omega)
    cases a <;> simp only [tl1, hd1] <;> (try rw [h1]) <;> (try rw [h2]) <;> simp only [pot] <;> omega
  · have hi := i.isLt
    have h1 : pot (jn (n + i.val) : NN) = 10 * (n + i.val) + 1 := pot_jn (by omega)
    have h2 : pot (jn (n + i.val + 1) : NN) = 10 * (n + i.val + 1) + 1 := pot_jn (by omega)
    cases a <;> simp only [tl1, hd1] <;> (try rw [h1]) <;> (try rw [h2]) <;> simp only [pot] <;> omega
  · have hj := j.isLt
    cases out <;> simp only [tl1, hd1, Bool.false_eq_true, if_false, if_true]
    · rw [pot_jn (by omega)]; simp [pot]
    · rw [pot_jn (k := n + m + j.val + 1) (by omega)]; simp [pot]; omega

/-! ## tails -/

lemma tl_s (a : AA) : tl1 a = .s ↔ a = .su1 ∨ ∃ i, a = .xa i .sT := by
  constructor
  · intro h
    rcases a with _ | ⟨i, a⟩ | ⟨i, a⟩ | ⟨j, p, out⟩
    · exact Or.inl rfl
    · cases a <;> simp only [tl1] at h <;> first
        | exact absurd h (jn_ne_s _) | exact Or.inr ⟨i, rfl⟩ | simp at h
    · cases a <;> simp only [tl1] at h <;> first | exact absurd h (jn_ne_s _) | simp at h
    · cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · exact absurd h (jn_ne_s _)
      · simp at h
  · rintro (rfl | ⟨i, rfl⟩) <;> rfl

lemma tl_x (i : Fin n) (a : AA) : tl1 a = jn i.val ↔ a = .xa i .inT ∨ a = .xa i .inF := by
  have hi := i.isLt
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j, p, out⟩
    · exact absurd h.symm (jn_ne_s _)
    · cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_X _ _ _) | exact absurd h.symm (jn_ne_s _)
        | (have := jn_inj (by omega) (by omega) h; have e : i' = i := Fin.ext this; subst e; simp)
    · have := i'.isLt
      cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_Y _ _ _)
        | (have := jn_inj (by omega) (by omega) h; omega)
    · have := j.isLt
      cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · have := jn_inj (by omega) (by omega) h; omega
      · exact absurd h.symm (jn_ne_W _ _ _)
  · rintro (rfl | rfl) <;> rfl

lemma tl_y (i : Fin m) (a : AA) : tl1 a = jn (n + i.val) ↔ a = .ya i .inT ∨ a = .ya i .inF := by
  have hi := i.isLt
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j, p, out⟩
    · exact absurd h.symm (jn_ne_s _)
    · have := i'.isLt
      cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_X _ _ _) | exact absurd h.symm (jn_ne_s _)
        | (have := jn_inj (by omega) (by omega) h; omega)
    · cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_Y _ _ _)
        | (have := jn_inj (by omega) (by omega) h; have e : i' = i := Fin.ext (by omega); subst e; simp)
    · have := j.isLt
      cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · have := jn_inj (by omega) (by omega) h; omega
      · exact absurd h.symm (jn_ne_W _ _ _)
  · rintro (rfl | rfl) <;> rfl

lemma tl_w (j : Fin ℓ) (a : AA) : tl1 a = jn (n + m + j.val) ↔ ∃ p, a = .wl j p false := by
  have hj := j.isLt
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j', p, out⟩
    · exact absurd h.symm (jn_ne_s _)
    · have := i'.isLt
      cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_X _ _ _) | exact absurd h.symm (jn_ne_s _)
        | (have := jn_inj (by omega) (by omega) h; omega)
    · have := i'.isLt
      cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h.symm (jn_ne_Y _ _ _)
        | (have := jn_inj (by omega) (by omega) h; omega)
    · have := j'.isLt
      cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · have := jn_inj (by omega) (by omega) h
        have e : j' = j := Fin.ext (by omega)
        subst e; exact ⟨p, rfl⟩
      · exact absurd h.symm (jn_ne_W _ _ _)
  · rintro ⟨p, rfl⟩; rfl

lemma tl_X (i : Fin n) (q : Fin 4) (a : AA) : tl1 a = .X i q ↔
    (q = 0 ∧ a = .xa i .midT) ∨ (q = 1 ∧ (a = .xa i .outT ∨ a = .xa i .crossTF)) ∨
    (q = 2 ∧ a = .xa i .midF) ∨ (q = 3 ∧ (a = .xa i .outF ∨ a = .xa i .outFt)) := by
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j, p, out⟩
    · simp [tl1] at h
    · cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h (jn_ne_X _ _ _)
        | (simp only [N1.X.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
        | simp at h
    · cases a <;> simp only [tl1] at h <;> first | exact absurd h (jn_ne_X _ _ _) | simp at h
    · cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · exact absurd h (jn_ne_X _ _ _)
      · simp at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> rfl

lemma tl_Y (i : Fin m) (b : Bool) (a : AA) : tl1 a = .Y i b ↔
    a = .ya i (if b then .outT else .outF) := by
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j, p, out⟩
    · simp [tl1] at h
    · cases a <;> simp only [tl1] at h <;> first | exact absurd h (jn_ne_Y _ _ _) | simp at h
    · cases a <;> simp only [tl1] at h <;>
        first
        | exact absurd h (jn_ne_Y _ _ _)
        | (simp only [N1.Y.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
    · cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · exact absurd h (jn_ne_Y _ _ _)
      · simp at h
  · rintro rfl; cases b <;> rfl

lemma tl_W (j : Fin ℓ) (p : Fin (len j)) (a : AA) : tl1 a = .W j p ↔ a = .wl j p true := by
  constructor
  · intro h
    rcases a with _ | ⟨i', a⟩ | ⟨i', a⟩ | ⟨j', p', out⟩
    · simp [tl1] at h
    · cases a <;> simp only [tl1] at h <;> first | exact absurd h (jn_ne_W _ _ _) | simp at h
    · cases a <;> simp only [tl1] at h <;> first | exact absurd h (jn_ne_W _ _ _) | simp at h
    · cases out <;> simp only [tl1, Bool.false_eq_true, if_false, if_true] at h
      · exact absurd h (jn_ne_W _ _ _)
      · simp only [N1.W.injEq] at h; obtain ⟨rfl, h⟩ := h; simp at h; subst h; rfl
  · rintro rfl; rfl

end IC1

end

-- ===== Solutions/ICC1b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction IC46

/-! # Theorem C.1: the paths `Q_i` and the regular paths -/

namespace IC1

variable {n m ℓ : ℕ} {len : Fin ℓ → ℕ}

local notation "NN" => N1 n m ℓ len
local notation "AA" => A1 n m ℓ len
local notation "DD" => D1 n m ℓ len

/-- in an acyclic digraph with a global potential every walk is a path -/
lemma walk_isPath {u w : NN} {l : List AA} (h : IsWalk DD u w l) : (D1 n m ℓ len).IsPath u w l.toFinset := by
  apply IC411.isPath_of_walk DD h
  have : (IC46.verts DD u l).Pairwise (fun x y => pot x < pot y) := by
    induction l generalizing u with
    | nil => simp [IC46.verts]
    | cons a l ih =>
      rw [isWalk_cons] at h
      have h2 := ih h.2
      simp only [IC46.verts, List.map_cons, List.pairwise_cons] at h2 ⊢
      refine ⟨?_, h2⟩
      intro v hv
      have hlt := pot_lt a
      simp only [D1_tail, D1_head] at h hlt
      rw [h.1] at hlt
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hlt
      · exact hlt.trans (h2.1 v hv)
  exact this.imp (fun h hxy => by rw [hxy] at h; exact lt_irrefl _ h)

/-- a chain of gadgets between consecutive junctions -/
lemma chain_walk (c : ℕ) (f : ℕ → List AA) :
    ∀ K, (∀ i < K, IsWalk DD (jn (c + i)) (jn (c + i + 1)) (f i)) →
      IsWalk DD (jn c) (jn (c + K)) ((List.range K).flatMap f) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hf
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih (fun i hi => hf i (by omega))).append DD (hf K (by omega))

/-- the `x`-part of a regular path -/
def xw (x : Fin n → Bool) (i : ℕ) : List AA :=
  if h : i < n then
    (if x ⟨i, h⟩ then [.xa ⟨i, h⟩ .inT, .xa ⟨i, h⟩ .midT, .xa ⟨i, h⟩ .outT]
     else [.xa ⟨i, h⟩ .inF, .xa ⟨i, h⟩ .midF, .xa ⟨i, h⟩ .outF])
  else []

/-- the `y`-part of a regular path -/
def yw (y : Fin m → Bool) (i : ℕ) : List AA :=
  if h : i < m then
    (if y ⟨i, h⟩ then [.ya ⟨i, h⟩ .inT, .ya ⟨i, h⟩ .outT] else [.ya ⟨i, h⟩ .inF, .ya ⟨i, h⟩ .outF])
  else []

/-- the clause part of a regular path, choosing literal `ch j` in clause `j` -/
def ww (ch : (j : Fin ℓ) → Fin (len j)) (j : ℕ) : List AA :=
  if h : j < ℓ then [.wl ⟨j, h⟩ (ch ⟨j, h⟩) false, .wl ⟨j, h⟩ (ch ⟨j, h⟩) true] else []

/-- the regular path of the assignment `(x, y)` and literal choice `ch` -/
def RPl (x : Fin n → Bool) (y : Fin m → Bool) (ch : (j : Fin ℓ) → Fin (len j)) : List AA :=
  .su1 :: ((List.range n).flatMap (xw x) ++ (List.range m).flatMap (yw y) ++
    (List.range ℓ).flatMap (ww ch))

lemma RPl_walk (x : Fin n → Bool) (y : Fin m → Bool) (ch : (j : Fin ℓ) → Fin (len j)) :
    IsWalk DD .s .t (RPl x y ch) := by
  rw [RPl, isWalk_cons]
  refine ⟨rfl, ?_⟩
  have hx := chain_walk (n := n) (m := m) (ℓ := ℓ) (len := len) 0 (xw x) n (by
    intro i hi
    simp only [xw, hi, dif_pos, zero_add]
    split <;> simp [tl1, hd1])
  have hy := chain_walk (n := n) (m := m) (ℓ := ℓ) (len := len) n (yw y) m (by
    intro i hi
    simp only [yw, hi, dif_pos]
    split <;> simp [tl1, hd1, Nat.add_assoc])
  have hw := chain_walk (n := n) (m := m) (ℓ := ℓ) (len := len) (n + m) (ww ch) ℓ (by
    intro i hi
    simp only [ww, hi, dif_pos]
    simp [tl1, hd1, Nat.add_assoc])
  simp only [zero_add] at hx
  have := (hx.append DD hy).append DD hw
  rw [jn_top] at this
  simpa [D1_head, hd1] using this

/-- membership in a regular path -/
def inRP (x : Fin n → Bool) (y : Fin m → Bool) (ch : (j : Fin ℓ) → Fin (len j)) : AA → Bool
  | .su1 => true
  | .xa i a => match a with
    | .inT => x i | .midT => x i | .outT => x i
    | .inF => !x i | .midF => !x i | .outF => !x i
    | .sT => false | .crossTF => false | .outFt => false
  | .ya i a => match a with
    | .inT => y i | .outT => y i | .inF => !y i | .outF => !y i
  | .wl j p _ => decide (p = ch j)

lemma mem_RPl (x : Fin n → Bool) (y : Fin m → Bool) (ch : (j : Fin ℓ) → Fin (len j)) (a : AA) :
    a ∈ RPl x y ch ↔ inRP x y ch a = true := by
  simp only [RPl, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (rfl | ((⟨i, hi, ha⟩ | ⟨i, hi, ha⟩) | ⟨i, hi, ha⟩))
    · rfl
    · simp only [xw, hi, dif_pos] at ha
      split at ha <;> rename_i hx <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
        rcases ha with rfl | rfl | rfl <;> simp [inRP, hx]
    · simp only [yw, hi, dif_pos] at ha
      split at ha <;> rename_i hy <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
        rcases ha with rfl | rfl <;> simp [inRP, hy]
    · simp only [ww, hi, dif_pos, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [inRP]
  · intro h
    rcases a with _ | ⟨i, a⟩ | ⟨i, a⟩ | ⟨j, p, out⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl (Or.inl ⟨i.val, i.isLt, ?_⟩))
      simp only [xw, i.isLt, dif_pos, Fin.eta]
      cases hx : x i <;> cases a <;> simp_all [inRP]
    · refine Or.inr (Or.inl (Or.inr ⟨i.val, i.isLt, ?_⟩))
      simp only [yw, i.isLt, dif_pos, Fin.eta]
      cases hy : y i <;> cases a <;> simp_all [inRP]
    · refine Or.inr (Or.inr ⟨j.val, j.isLt, ?_⟩)
      simp only [inRP, decide_eq_true_eq] at h
      subst h
      simp only [ww, j.isLt, dif_pos, Fin.eta]
      cases out <;> simp

/-- the path `Q_i = s → u_{i,T} → u'_{i,T} → u_{i,F} → u'_{i,F} → t` -/
def Ql (i : Fin n) : List AA := [.xa i .sT, .xa i .midT, .xa i .crossTF, .xa i .midF, .xa i .outFt]

lemma Ql_walk (i : Fin n) : IsWalk DD .s .t (Ql i) := by simp [Ql, tl1, hd1]

end IC1

end

-- ===== Solutions/ICC1c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction IdentifyControl.ThreeCopies IC46
open BudgetCoreExchange

/-! # Theorem C.1: forbidden pairs and valid paths -/

namespace IC1

variable (ψ : DNF)

lemma mem_L1 {a b : AE ψ} : (a, b) ∈ L1 ψ ↔
    (∃ i, a = .su1 ∧ b = .xa i .outFt) ∨ (∃ i, a = .xa i .sT ∧ b = .xa i .outT) ∨
    (∃ i, a = .xa i .sT ∧ b = .xa i .outF) ∨
    (∃ j p, a = litArc (litAt ψ j p) ∧ b = .wl j p false) := by
  simp only [L1, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map]
  constructor
  · rintro (⟨i, h | h | h⟩ | ⟨j, p, h⟩)
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr (Or.inl ⟨i, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, p, h.1.symm, h.2.symm⟩))
  · rintro (⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨j, p, h⟩)
    · exact Or.inl ⟨i, Or.inl h⟩
    · exact Or.inl ⟨i, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨i, Or.inr (Or.inr h)⟩
    · exact Or.inr ⟨j, p, h.1.symm, h.2.symm⟩

lemma pair_sub {X : Type} [DecidableEq X] {a b : X} {P : Finset X} :
    ({a, b} : Finset X) ⊆ P ↔ a ∈ P ∧ b ∈ P := by
  constructor
  · intro h; exact ⟨h (by simp), h (by simp)⟩
  · rintro ⟨ha, hb⟩ z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- a set avoids all forbidden pairs iff it contains no listed pair -/
lemma valid_iff_pairs {P : Finset (AE ψ)} :
    (∀ f ∈ FpL (L1 ψ), ¬ f ⊆ P) ↔ ∀ a b, (a, b) ∈ L1 ψ → ¬ (a ∈ P ∧ b ∈ P) := by
  constructor
  · intro h a b hab hP
    exact h {a, b} ⟨(a, b), hab, rfl⟩ (pair_sub.2 hP)
  · rintro h f ⟨⟨a, b⟩, hab, rfl⟩ hf
    exact h a b hab (pair_sub.1 hf)

lemma inRP_litArc (x : Fin ψ.n → Bool) (y : Fin ψ.m → Bool)
    (ch : (j : Fin ψ.terms.length) → Fin (lens ψ j)) (z : Lit ψ.n ψ.m) :
    inRP x y ch (litArc z : AE ψ) = DNF.litTrue x y z := by
  obtain ⟨v, b⟩ := z
  cases v <;> cases b <;> simp [litArc, inRP, DNF.litTrue]

/-- regular paths through falsified literals are valid -/
lemma RP_valid (x : Fin ψ.n → Bool) (y : Fin ψ.m → Bool)
    (ch : (j : Fin ψ.terms.length) → Fin (lens ψ j))
    (hch : ∀ j, DNF.litTrue x y (litAt ψ j (ch j)) = false) :
    (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) (RPl x y ch).toFinset := by
  refine ⟨walk_isPath (RPl_walk x y ch), (valid_iff_pairs ψ).2 ?_⟩
  intro a b hab hP
  simp only [List.mem_toFinset, mem_RPl] at hP
  rcases (mem_L1 ψ).1 hab with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, p, rfl, rfl⟩
  · simp [inRP] at hP
  · simp [inRP] at hP
  · simp [inRP] at hP
  · obtain ⟨h1, h2⟩ := hP
    simp only [inRP, decide_eq_true_eq] at h2
    subst h2
    rw [inRP_litArc] at h1
    rw [hch j] at h1
    exact Bool.false_ne_true h1

lemma Q_valid (i : Fin ψ.n) :
    (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) (Ql i).toFinset := by
  refine ⟨walk_isPath (Ql_walk i), (valid_iff_pairs ψ).2 ?_⟩
  intro a b hab hP
  simp only [List.mem_toFinset, Ql, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases (mem_L1 ψ).1 hab with ⟨i', rfl, rfl⟩ | ⟨i', rfl, rfl⟩ | ⟨i', rfl, rfl⟩ | ⟨j, p, rfl, rfl⟩ <;>
    simp at hP

end IC1

end

-- ===== Solutions/ICC1d.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction IdentifyControl.ThreeCopies IC46
open BudgetCoreExchange

/-! # Theorem C.1: analysis of valid paths -/

namespace IC1

variable (ψ : DNF)

local notation "NT" => ψ.n + ψ.m + ψ.terms.length

lemma pair_excl {P : Finset (AE ψ)} (hv : ∀ f ∈ FpL (L1 ψ), ¬ f ⊆ P) {a b : AE ψ}
    (hab : (a, b) ∈ L1 ψ) (ha : a ∈ P) (hb : b ∈ P) : False :=
  (valid_iff_pairs ψ).1 hv a b hab ⟨ha, hb⟩

theorem analyze {P : Finset (AE ψ)} (hP : (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) P)
    (x : Fin ψ.n → Bool) (hav : ∀ i, (.xa i (if x i then .midF else .midT) : AE ψ) ∉ P) :
    ∃ y : Fin ψ.m → Bool, ¬ ψ.Eval x y := by
  have hL := (ICT.isPath_iff_loc _ (by simp)).1 hP.1
  have hv := hP.2
  have nxt : ∀ a ∈ P, (hd1 a : NV ψ) ≠ .t → ∃ b ∈ P, (tl1 b : NV ψ) = hd1 a :=
    fun a ha h => hL.succ a ha h
  obtain ⟨a0, ha0, ha0s⟩ := hL.st
  rcases (tl_s a0).1 ha0s with rfl | ⟨i, rfl⟩
  swap
  · -- a path starting with `(s, u_{i,T})` contains both middle arcs
    exfalso
    obtain ⟨b1, hb1, h1⟩ := nxt _ ha0 (by simp [hd1])
    rcases (tl_X i 0 b1).1 h1 with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
    obtain ⟨b2, hb2, h2⟩ := nxt _ hb1 (by simp [hd1])
    rcases (tl_X i 1 b2).1 h2 with ⟨h, -⟩ | ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
    · exact pair_excl ψ hv ((mem_L1 ψ).2 (Or.inr (Or.inl ⟨i, rfl, rfl⟩))) ha0 hb2
    obtain ⟨b3, hb3, h3⟩ := nxt _ hb2 (by simp [hd1])
    rcases (tl_X i 2 b3).1 h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> try simp at h
    have := hav i
    cases hx : x i <;> simp only [hx] at this <;> simp_all
  have hFt : ∀ i, (.xa i .outFt : AE ψ) ∉ P := fun i h =>
    pair_excl ψ hv ((mem_L1 ψ).2 (Or.inl ⟨i, rfl, rfl⟩)) ha0 h
  -- through each gadget
  have stepX : ∀ i : Fin ψ.n, (∃ b ∈ P, (tl1 b : NV ψ) = jn i.val) →
      ∃ a ∈ P, (hd1 a : NV ψ) = jn (i.val + 1) := by
    rintro i ⟨b, hb, hbt⟩
    rcases (tl_x i b).1 hbt with rfl | rfl
    · obtain ⟨b1, hb1, h1⟩ := nxt _ hb (by simp [hd1])
      rcases (tl_X i 0 b1).1 h1 with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
      obtain ⟨b2, hb2, h2⟩ := nxt _ hb1 (by simp [hd1])
      rcases (tl_X i 1 b2).1 h2 with ⟨h, -⟩ | ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
      · exact ⟨_, hb2, rfl⟩
      obtain ⟨b3, hb3, h3⟩ := nxt _ hb2 (by simp [hd1])
      rcases (tl_X i 2 b3).1 h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> try simp at h
      obtain ⟨b4, hb4, h4⟩ := nxt _ hb3 (by simp [hd1])
      rcases (tl_X i 3 b4).1 h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl⟩ <;> try simp at h
      · exact ⟨_, hb4, rfl⟩
      · exact absurd hb4 (hFt i)
    · obtain ⟨b3, hb3, h3⟩ := nxt _ hb (by simp [hd1])
      rcases (tl_X i 2 b3).1 h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> try simp at h
      obtain ⟨b4, hb4, h4⟩ := nxt _ hb3 (by simp [hd1])
      rcases (tl_X i 3 b4).1 h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl⟩ <;> try simp at h
      · exact ⟨_, hb4, rfl⟩
      · exact absurd hb4 (hFt i)
  have stepY : ∀ i : Fin ψ.m, (∃ b ∈ P, (tl1 b : NV ψ) = jn (ψ.n + i.val)) →
      ∃ a ∈ P, (hd1 a : NV ψ) = jn (ψ.n + i.val + 1) := by
    rintro i ⟨b, hb, hbt⟩
    rcases (tl_y i b).1 hbt with rfl | rfl
    · obtain ⟨b1, hb1, h1⟩ := nxt _ hb (by simp [hd1])
      simp only [hd1] at h1; rw [tl_Y] at h1; subst h1
      exact ⟨_, hb1, rfl⟩
    · obtain ⟨b1, hb1, h1⟩ := nxt _ hb (by simp [hd1])
      simp only [hd1] at h1; rw [tl_Y] at h1; subst h1
      exact ⟨_, hb1, rfl⟩
  have stepW : ∀ j : Fin ψ.terms.length,
      (∃ b ∈ P, (tl1 b : NV ψ) = jn (ψ.n + ψ.m + j.val)) →
      ∃ a ∈ P, (hd1 a : NV ψ) = jn (ψ.n + ψ.m + j.val + 1) := by
    rintro j ⟨b, hb, hbt⟩
    obtain ⟨p, rfl⟩ := (tl_w j b).1 hbt
    obtain ⟨b1, hb1, h1⟩ := nxt _ hb (by simp [hd1])
    simp only [hd1, Bool.false_eq_true, if_false] at h1
    rw [tl_W] at h1; subst h1
    exact ⟨_, hb1, rfl⟩
  -- every junction is reached
  have reach : ∀ k ≤ NT, ∃ a ∈ P, (hd1 a : NV ψ) = jn k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨_, ha0, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, hak⟩ := ih (by omega)
      have hT : ∃ b ∈ P, (tl1 b : NV ψ) = jn k := by
        obtain ⟨b, hb, h⟩ := nxt a ha (by rw [hak]; exact jn_ne_t (by omega))
        exact ⟨b, hb, h.trans hak⟩
      by_cases h1 : k < ψ.n
      · exact stepX ⟨k, h1⟩ hT
      · by_cases h2 : k < ψ.n + ψ.m
        · have e : ψ.n + (k - ψ.n) = k := by omega
          have := stepY ⟨k - ψ.n, by omega⟩ (by simpa only [e] using hT)
          simpa only [e] using this
        · have e : ψ.n + ψ.m + (k - ψ.n - ψ.m) = k := by omega
          have := stepW ⟨k - ψ.n - ψ.m, by omega⟩ (by simpa only [e] using hT)
          simpa only [e] using this
  have tails : ∀ k < NT, ∃ b ∈ P, (tl1 b : NV ψ) = jn k := by
    intro k hk
    obtain ⟨a, ha, hak⟩ := reach k (by omega)
    obtain ⟨b, hb, h⟩ := nxt a ha (by rw [hak]; exact jn_ne_t hk)
    exact ⟨b, hb, h.trans hak⟩
  -- the `x`-choices
  have hx : ∀ i : Fin ψ.n, (x i = true → (.xa i .inT : AE ψ) ∈ P) ∧
      (x i = false → (.xa i .inF : AE ψ) ∈ P) := by
    intro i
    obtain ⟨b, hb, hbt⟩ := tails i.val (by omega)
    have hT : (.xa i .inT : AE ψ) ∈ P → (.xa i .midT : AE ψ) ∈ P := by
      intro h
      obtain ⟨b1, hb1, h1⟩ := nxt _ h (by simp [hd1])
      rcases (tl_X i 0 b1).1 h1 with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
      exact hb1
    have hF : (.xa i .inF : AE ψ) ∈ P → (.xa i .midF : AE ψ) ∈ P := by
      intro h
      obtain ⟨b1, hb1, h1⟩ := nxt _ h (by simp [hd1])
      rcases (tl_X i 2 b1).1 h1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> try simp at h
      exact hb1
    have := hav i
    rcases (tl_x i b).1 hbt with rfl | rfl
    · constructor
      · intro _; exact hb
      · intro h; rw [h] at this; exact absurd (hT hb) this
    · constructor
      · intro h; rw [h] at this; exact absurd (hF hb) this
      · intro _; exact hb
  -- the `y`-assignment read off the path
  refine ⟨fun i => decide ((.ya i .inT : AE ψ) ∈ P), ?_⟩
  set y : Fin ψ.m → Bool := fun i => decide ((.ya i .inT : AE ψ) ∈ P)
  have hy : ∀ i : Fin ψ.m, (y i = true → (.ya i .inT : AE ψ) ∈ P) ∧
      (y i = false → (.ya i .inF : AE ψ) ∈ P) := by
    intro i
    refine ⟨fun h => by simpa [y] using h, fun h => ?_⟩
    obtain ⟨b, hb, hbt⟩ := tails (ψ.n + i.val) (by omega)
    rcases (tl_y i b).1 hbt with rfl | rfl
    · simp [y, hb] at h
    · exact hb
  have hlit : ∀ z : Lit ψ.n ψ.m, DNF.litTrue x y z = true → (litArc z : AE ψ) ∈ P := by
    rintro ⟨v, b⟩ h
    cases v with
    | inl i =>
      cases b <;> simp only [DNF.litTrue, litArc, Bool.false_eq_true, if_false, if_true,
        beq_false, beq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
      · exact (hx i).2 h
      · exact (hx i).1 h
    | inr i =>
      cases b <;> simp only [DNF.litTrue, litArc, Bool.false_eq_true, if_false, if_true,
        beq_false, beq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
      · exact (hy i).2 h
      · exact (hy i).1 h
  rintro ⟨t, ht, hall⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
  obtain ⟨b, hb, hbt⟩ := tails (ψ.n + ψ.m + j.val) (by omega)
  obtain ⟨p, rfl⟩ := (tl_w j b).1 hbt
  have hz := hall (litAt ψ j p) (List.get_mem _ _)
  exact pair_excl ψ hv ((mem_L1 ψ).2 (Or.inr (Or.inr (Or.inr ⟨j, p, rfl, rfl⟩)))) (hlit _ hz) hb

end IC1

end

-- ===== Solutions/ICC1e.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction IdentifyControl.ThreeCopies IC46
open BudgetCoreExchange

/-! # Theorem C.1: the equivalence and the restriction -/

namespace IC1

variable (ψ : DNF)

lemma falsify {x : Fin ψ.n → Bool} {y : Fin ψ.m → Bool} (h : ¬ ψ.Eval x y) :
    ∀ j, ∃ p, DNF.litTrue x y (litAt ψ j p) = false := by
  intro j
  by_contra hc
  push Not at hc
  apply h
  refine ⟨ψ.terms.get j, List.get_mem _ _, fun z hz => ?_⟩
  obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hz
  have := hc p
  simpa [litAt] using this

lemma mem_Ql {i : Fin ψ.n} {a : AE ψ} : a ∈ Ql i ↔
    a = .xa i .sT ∨ a = .xa i .midT ∨ a = .xa i .crossTF ∨ a = .xa i .midF ∨ a = .xa i .outFt := by
  simp [Ql]

/-- Theorem C.1, the equivalence -/
theorem c1_iff :
    (∃ S : Finset (AE ψ), S.card ≤ ψ.n ∧
      ∀ P, (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) P → ∃ e ∈ P, e ∈ S) ↔ ψ.QTrue := by
  constructor
  · rintro ⟨S, hk, hS⟩
    -- every `Q_i` meets `S`
    have hQ : ∀ i : Fin ψ.n, ∃ e, e ∈ Ql i ∧ e ∈ S := by
      intro i
      obtain ⟨e, he, heS⟩ := hS _ (Q_valid ψ i)
      exact ⟨e, List.mem_toFinset.1 he, heS⟩
    choose f hfQ hfS using hQ
    have hfi : ∀ i, ∃ q, f i = .xa i q := by
      intro i
      rcases (mem_Ql ψ).1 (hfQ i) with h | h | h | h | h <;> exact ⟨_, h⟩
    have finj : Function.Injective f := by
      intro i i' h
      obtain ⟨q, hq⟩ := hfi i
      obtain ⟨q', hq'⟩ := hfi i'
      rw [hq, hq'] at h
      simp only [A1.xa.injEq] at h
      exact h.1
    have hSeq : Finset.univ.image f = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
        exact hfS i
      · rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]
        exact hk
    refine ⟨fun i => decide ((.xa i .midF : AE ψ) ∈ S), fun y => ?_⟩
    by_contra hE
    choose ch hch using falsify ψ hE
    obtain ⟨e, he, heS⟩ := hS _ (RP_valid ψ _ y ch hch)
    rw [List.mem_toFinset, mem_RPl] at he
    rw [← hSeq] at heS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 heS
    rcases (mem_Ql ψ).1 (hfQ i) with h | h | h | h | h <;> rw [h] at he <;>
      simp only [inRP, Bool.false_eq_true] at he
    · -- `f i = midT` but `midF ∈ S`
      have hmid : (.xa i .midF : AE ψ) ∈ S := by simpa using he
      rw [← hSeq] at hmid
      obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hmid
      obtain ⟨q, hq⟩ := hfi i'
      rw [hq] at hi'
      simp only [A1.xa.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      rw [hq] at h; simp at h
    · -- `f i = midF ∈ S`
      have : (.xa i .midF : AE ψ) ∈ S := h ▸ hfS i
      simp [this] at he
  · rintro ⟨x, hx⟩
    refine ⟨Finset.univ.image (fun i => (.xa i (if x i then .midF else .midT) : AE ψ)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro P hP
      by_contra h
      push Not at h
      obtain ⟨y, hy⟩ := analyze ψ hP x (fun i hi => h _ hi (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact hy (hx y)

/-- Theorem C.1, the restriction: every arc lies on a valid path -/
theorem c1_cover
    (hx : ∀ i b, ∃ x y, x i = b ∧ ¬ ψ.Eval x y) (hy : ∀ i b, ∃ x y, y i = b ∧ ¬ ψ.Eval x y)
    (hz : ∀ j p, ∃ x y, DNF.litTrue x y (litAt ψ j p) = false ∧ ¬ ψ.Eval x y)
    (h0 : ∃ x y, ¬ ψ.Eval x y) (a : AE ψ) :
    ∃ P, (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) P ∧ a ∈ P := by
  -- a regular path through a falsifying assignment
  have reg : ∀ x y, ¬ ψ.Eval x y → ∀ b : AE ψ, (∀ ch : (j : Fin ψ.terms.length) → Fin (lens ψ j),
      (∀ j, DNF.litTrue x y (litAt ψ j (ch j)) = false) → inRP x y ch b = true) →
      ∃ P, (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) P ∧ b ∈ P := by
    intro x y hE b hb
    choose ch hch using falsify ψ hE
    exact ⟨_, RP_valid ψ x y ch hch, List.mem_toFinset.2 ((mem_RPl x y ch b).2 (hb ch hch))⟩
  have viaQ : ∀ i (q : XA), (.xa i q : AE ψ) ∈ Ql i →
      ∃ P, (Dψ ψ).IsValidPath .s .t (FpL (L1 ψ)) P ∧ (.xa i q : AE ψ) ∈ P :=
    fun i q h => ⟨_, Q_valid ψ i, List.mem_toFinset.2 h⟩
  rcases a with _ | ⟨i, q⟩ | ⟨i, q⟩ | ⟨j, p, out⟩
  · obtain ⟨x, y, hE⟩ := h0
    exact reg x y hE _ (fun _ _ => rfl)
  · cases q
    · obtain ⟨x, y, hxi, hE⟩ := hx i true
      exact reg x y hE _ (fun _ _ => by simp [inRP, hxi])
    · exact viaQ i _ (by simp [Ql])
    · obtain ⟨x, y, hxi, hE⟩ := hx i true
      exact reg x y hE _ (fun _ _ => by simp [inRP, hxi])
    · obtain ⟨x, y, hxi, hE⟩ := hx i false
      exact reg x y hE _ (fun _ _ => by simp [inRP, hxi])
    · exact viaQ i _ (by simp [Ql])
    · obtain ⟨x, y, hxi, hE⟩ := hx i false
      exact reg x y hE _ (fun _ _ => by simp [inRP, hxi])
    · exact viaQ i _ (by simp [Ql])
    · exact viaQ i _ (by simp [Ql])
    · exact viaQ i _ (by simp [Ql])
  · cases q
    · obtain ⟨x, y, hyi, hE⟩ := hy i true
      exact reg x y hE _ (fun _ _ => by simp [inRP, hyi])
    · obtain ⟨x, y, hyi, hE⟩ := hy i true
      exact reg x y hE _ (fun _ _ => by simp [inRP, hyi])
    · obtain ⟨x, y, hyi, hE⟩ := hy i false
      exact reg x y hE _ (fun _ _ => by simp [inRP, hyi])
    · obtain ⟨x, y, hyi, hE⟩ := hy i false
      exact reg x y hE _ (fun _ _ => by simp [inRP, hyi])
  · obtain ⟨x, y, hzf, hE⟩ := hz j p
    choose ch hch using falsify ψ hE
    let ch' := Function.update ch j p
    have hch' : ∀ j', DNF.litTrue x y (litAt ψ j' (ch' j')) = false := by
      intro j'
      by_cases h : j' = j
      · subst h; simp [ch', hzf]
      · simp only [ch', Function.update_of_ne h]; exact hch j'
    refine ⟨_, RP_valid ψ x y ch' hch', List.mem_toFinset.2 ((mem_RPl x y ch' _).2 ?_)⟩
    simp [inRP, ch']

end IC1

end

-- ===== Solutions/ICC1f.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction IdentifyControl.ThreeCopies IC46
open BudgetCoreExchange

/-! # Theorem C.1: the preprocessed formula -/

namespace IC1

variable (φ : DNF)

/-- the lifted literal -/
def lift (z : Lit φ.n φ.m) : Lit (φ.n + 2) (φ.m + 2) :=
  (match z.1 with
    | .inl i => .inl (Fin.castAdd 2 i)
    | .inr i => .inr (Fin.castAdd 2 i), z.2)

lemma pre_terms : (pre φ).terms =
    φ.terms.map (fun t => t.map (lift φ) ++
      [(.inr (Fin.natAdd φ.m 0), false), (.inr (Fin.natAdd φ.m 1), false)]) ++
    [[(.inl (Fin.natAdd φ.n 0), true), (.inr (Fin.natAdd φ.m 0), true)],
     [(.inl (Fin.natAdd φ.n 1), true), (.inr (Fin.natAdd φ.m 1), true)]] := rfl

lemma litTrue_lift (x : Fin (φ.n + 2) → Bool) (y : Fin (φ.m + 2) → Bool) (z : Lit φ.n φ.m) :
    DNF.litTrue x y (lift φ z) = DNF.litTrue (fun i => x (Fin.castAdd 2 i)) (fun i => y (Fin.castAdd 2 i)) z := by
  obtain ⟨v, b⟩ := z
  cases v <;> rfl

lemma eval_pre (x : Fin (φ.n + 2) → Bool) (y : Fin (φ.m + 2) → Bool) :
    (pre φ).Eval x y ↔
      (φ.Eval (fun i => x (Fin.castAdd 2 i)) (fun i => y (Fin.castAdd 2 i)) ∧
        y (Fin.natAdd φ.m 0) = false ∧ y (Fin.natAdd φ.m 1) = false) ∨
      (x (Fin.natAdd φ.n 0) = true ∧ y (Fin.natAdd φ.m 0) = true) ∨
      (x (Fin.natAdd φ.n 1) = true ∧ y (Fin.natAdd φ.m 1) = true) := by
  show (∃ t ∈ (pre φ).terms, ∀ z ∈ t, DNF.litTrue x y z = true) ↔ _
  rw [pre_terms]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, (⟨t0, ht0, rfl⟩ | rfl | rfl), ht⟩
    · left
      refine ⟨⟨t0, ht0, fun z hz => ?_⟩, ?_, ?_⟩
      · have := ht (lift φ z) (List.mem_append_left _ (List.mem_map_of_mem hz))
        rwa [litTrue_lift] at this
      · have := ht _ (List.mem_append_right _ (List.mem_cons_self))
        simpa [DNF.litTrue] using this
      · have := ht _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simpa [DNF.litTrue] using this
    · right; left
      exact ⟨by simpa [DNF.litTrue] using ht _ List.mem_cons_self,
        by simpa [DNF.litTrue] using ht _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · right; right
      exact ⟨by simpa [DNF.litTrue] using ht _ List.mem_cons_self,
        by simpa [DNF.litTrue] using ht _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro (⟨⟨t0, ht0, h⟩, ha, hb⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨_, Or.inl ⟨t0, ht0, rfl⟩, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
        rw [litTrue_lift]; exact h z0 hz0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [DNF.litTrue, ha, hb]
    · refine ⟨_, Or.inr (Or.inl rfl), fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [DNF.litTrue, h1, h2]
    · refine ⟨_, Or.inr (Or.inr rfl), fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [DNF.litTrue, h1, h2]

lemma castAdd_ne_natAdd {k : ℕ} (i : Fin k) (j : Fin 2) : Fin.castAdd 2 i ≠ Fin.natAdd k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem pre_qtrue : (pre φ).QTrue ↔ φ.QTrue := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x (Fin.castAdd 2 i), fun y => ?_⟩
    let y' : Fin (φ.m + 2) → Bool := fun k => if h : k.val < φ.m then y ⟨k.val, h⟩ else false
    rcases (eval_pre φ x y').1 (hx y') with ⟨h, -, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · simpa [y'] using h
    · simp [y'] at h
    · simp [y'] at h
  · rintro ⟨x, hx⟩
    let x' : Fin (φ.n + 2) → Bool := fun k => if h : k.val < φ.n then x ⟨k.val, h⟩ else true
    refine ⟨x', fun y => (eval_pre φ x' y).2 ?_⟩
    by_cases ha : y (Fin.natAdd φ.m 0) = true
    · exact Or.inr (Or.inl ⟨by simp [x'], ha⟩)
    · by_cases hb : y (Fin.natAdd φ.m 1) = true
      · exact Or.inr (Or.inr ⟨by simp [x'], hb⟩)
      · left
        refine ⟨?_, by simpa using ha, by simpa using hb⟩
        simpa [x'] using hx (fun i => y (Fin.castAdd 2 i))

lemma pre_hx (i : Fin (pre φ).n) (b : Bool) : ∃ x y, x i = b ∧ ¬ (pre φ).Eval x y := by
  let x : Fin (φ.n + 2) → Bool := fun k => if k = i then b else false
  let y : Fin (φ.m + 2) → Bool := fun k =>
    if k = Fin.natAdd φ.m 0 then !(x (Fin.natAdd φ.n 0))
    else if k = Fin.natAdd φ.m 1 then !(x (Fin.natAdd φ.n 1)) else true
  refine ⟨x, y, by simp [x], fun h => ?_⟩
  have hab : Fin.natAdd φ.n (0 : Fin 2) ≠ Fin.natAdd φ.n 1 := by simp
  have hab' : Fin.natAdd φ.m (0 : Fin 2) ≠ Fin.natAdd φ.m 1 := by simp
  rcases (eval_pre φ x y).1 h with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [y, if_true, hab'.symm, if_false, Bool.not_eq_false'] at h1 h2
    simp only [x] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;> simp_all
  · simp [y, h1] at h2
  · simp [y, hab'.symm, h1] at h2

lemma pre_hy (i : Fin (pre φ).m) (b : Bool) : ∃ x y, y i = b ∧ ¬ (pre φ).Eval x y := by
  let y : Fin (φ.m + 2) → Bool := fun k => if k = i then b else true
  refine ⟨fun _ => false, y, by simp [y], fun h => ?_⟩
  have hab' : Fin.natAdd φ.m (0 : Fin 2) ≠ Fin.natAdd φ.m 1 := by simp
  rcases (eval_pre φ _ y).1 h with ⟨-, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · simp only [y] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;> simp_all
  · simp at h1
  · simp at h1

/-- the literals of `pre φ` never are `¬x_a` or `¬x_b` -/
lemma pre_lit (z : Lit (pre φ).n (pre φ).m) (hz : ∃ t ∈ (pre φ).terms, z ∈ t) :
    z ≠ (.inl (Fin.natAdd φ.n 0), false) ∧ z ≠ (.inl (Fin.natAdd φ.n 1), false) := by
  obtain ⟨t, ht, hzt⟩ := hz
  change t ∈ (pre φ).terms at ht
  rw [pre_terms] at ht
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨t0, -, rfl⟩ | rfl | rfl
  · rcases List.mem_append.1 hzt with hz | hz
    · obtain ⟨⟨v, b⟩, -, rfl⟩ := List.mem_map.1 hz
      cases v <;> simp [lift, castAdd_ne_natAdd]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzt
    rcases hzt with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzt
    rcases hzt with rfl | rfl <;> simp

lemma pre_hz (j : Fin (pre φ).terms.length) (p : Fin (lens (pre φ) j)) :
    ∃ x y, DNF.litTrue x y (litAt (pre φ) j p) = false ∧ ¬ (pre φ).Eval x y := by
  set z := litAt (pre φ) j p with hzdef
  have hz := pre_lit φ z ⟨_, List.get_mem _ j, List.get_mem _ p⟩
  obtain ⟨v, pol⟩ := z
  let x : Fin (φ.n + 2) → Bool := fun k => if Sum.inl k = v then !pol else false
  let y : Fin (φ.m + 2) → Bool := fun k => if Sum.inr k = v then !pol else true
  refine ⟨x, y, ?_, fun h => ?_⟩
  · cases v <;> simp [DNF.litTrue, x, y]
  have hab' : Fin.natAdd φ.m (0 : Fin 2) ≠ Fin.natAdd φ.m 1 := by simp
  rcases (eval_pre φ x y).1 h with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [y] at h1 h2
    split_ifs at h1 h2 with e1 e2
    · rw [← e2] at e1; simp at e1
    all_goals simp_all
  · simp only [x, y] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;> simp_all
  · simp only [x, y] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;> simp_all

/-- Theorem C.1 for the preprocessed formula -/
theorem c1_main :
    ((∃ S : Finset (AE (pre φ)), S.card ≤ (pre φ).n ∧
      ∀ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P → ∃ e ∈ P, e ∈ S) ↔ φ.QTrue) ∧
    ∀ a : AE (pre φ), ∃ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P ∧ a ∈ P := by
  refine ⟨(c1_iff (pre φ)).trans (pre_qtrue φ), c1_cover (pre φ) (pre_hx φ) (pre_hy φ) (pre_hz φ) ?_⟩
  obtain ⟨x, y, -, h⟩ := pre_hy φ (Fin.natAdd φ.m 0) true
  exact ⟨x, y, h⟩

end IC1

end


open IdentifyControl IdentifyControl.PathInterdiction IdentifyControl.ThreeCopies BudgetCoreExchange in
theorem solution (φ : DNF) :
    ((∃ S : Finset (AE (pre φ)), S.card ≤ (pre φ).n ∧
      ∀ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P → ∃ e ∈ P, e ∈ S) ↔ φ.QTrue) ∧
    ∀ a : AE (pre φ), ∃ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P ∧ a ∈ P :=
  IC1.c1_main φ
