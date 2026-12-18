-- Prove2me | solution 1 for IdentifyControl.VCG.claim_4_5_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:48:03.363972+00:00
-- url     : https://prove2.me/submissions/7fb93c57-d607-4f34-a00c-dd2eeb94b9a1

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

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

-- ===== Solutions/IC45a.lean =====
section

set_option autoImplicit false

/-! # The `s`-`t`-paths of the vertex-cover gadget -/

namespace IdentifyControl.VCG

open ICT

variable {p q l : ℕ} (ends : Fin q → Fin p × Fin p)

/-- the arc set of the path `s → u_e → v_i → t`, `v = endp ends e b` -/
def pa (x : Fin q × Bool × Fin l) : Finset (Arc p q l) :=
  {aA x.1, aB x.1 x.2.1 x.2.2, aC (endp ends x.1 x.2.1) x.2.2}

lemma pa_isPath (x : Fin q × Bool × Fin l) :
    (vcG ends l).IsPath (sN p q l) (tN p q l) (pa ends x) := by
  obtain ⟨e, b, i⟩ := x
  refine ⟨3, ![sN p q l, Sum.inr (Sum.inl e), Sum.inr (Sum.inr (endp ends e b, i)), tN p q l],
    ![aA e, aB e b i, aC (endp ends e b) i], ?_, rfl, rfl, ?_, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [sN, tN]
  · intro k
    fin_cases k <;> exact ⟨rfl, rfl⟩
  · ext a
    simp only [pa, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp

lemma sN_ne_tN : sN p q l ≠ tN p q l := by simp [sN, tN]

lemma isPath_iff (P : Finset (Arc p q l)) :
    (vcG ends l).IsPath (sN p q l) (tN p q l) P ↔ ∃ x, P = pa ends x := by
  constructor
  · intro h
    have hL := loc_of_isPath (vcG ends l) sN_ne_tN h
    obtain ⟨a, ha, has⟩ := hL.st
    rcases a with e | ⟨e', b, i⟩ | ⟨v, i⟩
    swap
    · exact absurd has (by simp [vcG, sN])
    swap
    · exact absurd has (by simp [vcG, sN])
    obtain ⟨c1, hc1, hc1t⟩ := hL.succ _ ha (by simp [vcG, tN])
    rcases c1 with e1 | ⟨e1, b, i⟩ | ⟨v, i⟩
    · exact absurd hc1t (by simp [vcG])
    swap
    · exact absurd hc1t (by simp [vcG])
    have he1 : e1 = e := by simpa [vcG] using hc1t
    subst he1
    obtain ⟨c2, hc2, hc2t⟩ := hL.succ _ hc1 (by simp [vcG, tN])
    rcases c2 with e2 | ⟨e2, b2, i2⟩ | ⟨v, i2⟩
    · exact absurd hc2t (by simp [vcG])
    · exact absurd hc2t (by simp [vcG])
    have hv : (v, i2) = (endp ends e1 b, i) := by simpa [vcG] using hc2t
    simp only [Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨(e1, b, i2), ?_⟩
    symm
    apply loc_sub_eq (vcG ends l) (loc_of_isPath (vcG ends l) sN_ne_tN (pa_isPath ends _)) hL
    intro a h'
    simp only [pa, Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl | rfl
    · exact ha
    · exact hc1
    · exact hc2
  · rintro ⟨x, rfl⟩
    exact pa_isPath ends x

theorem xpath_eq :
    (vcG ends l).Xpath (sN p q l) (tN p q l) =
      Set.range (fun x : Fin q × Bool × Fin l => Digraph.indicator (pa ends x)) := by
  ext y
  simp only [Digraph.Xpath, Set.mem_setOf_eq, Set.mem_range, isPath_iff]
  constructor
  · rintro ⟨P, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩

end IdentifyControl.VCG

end

-- ===== Solutions/IC45b.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # Claim 4.5 of the proof of Theorem 4.4 -/

namespace IdentifyControl.VCG

open Finset

variable {p q l : ℕ} (ends : Fin q → Fin p × Fin p)

@[simp] lemma aA_inj {e e' : Fin q} : (aA e : Arc p q l) = aA e' ↔ e = e' := by simp [aA]
@[simp] lemma aB_inj {e e' : Fin q} {b b' : Bool} {i i' : Fin l} :
    (aB e b i : Arc p q l) = aB e' b' i' ↔ e = e' ∧ b = b' ∧ i = i' := by simp [aB]
@[simp] lemma aC_inj {v v' : Fin p} {i i' : Fin l} :
    (aC v i : Arc p q l) = aC v' i' ↔ v = v' ∧ i = i' := by simp [aC]
@[simp] lemma aA_ne_aB {e e' : Fin q} {b : Bool} {i : Fin l} : (aA e : Arc p q l) ≠ aB e' b i := by
  simp [aA, aB]
@[simp] lemma aB_ne_aA {e e' : Fin q} {b : Bool} {i : Fin l} : (aB e' b i : Arc p q l) ≠ aA e := by
  simp [aA, aB]
@[simp] lemma aA_ne_aC {e : Fin q} {v : Fin p} {i : Fin l} : (aA e : Arc p q l) ≠ aC v i := by
  simp [aA, aC]
@[simp] lemma aC_ne_aA {e : Fin q} {v : Fin p} {i : Fin l} : (aC v i : Arc p q l) ≠ aA e := by
  simp [aA, aC]
@[simp] lemma aB_ne_aC {e : Fin q} {b : Bool} {v : Fin p} {i i' : Fin l} :
    (aB e b i : Arc p q l) ≠ aC v i' := by simp [aB, aC]
@[simp] lemma aC_ne_aB {e : Fin q} {b : Bool} {v : Fin p} {i i' : Fin l} :
    (aC v i' : Arc p q l) ≠ aB e b i := by simp [aB, aC]

/-- the node `v_i` through which the path `x` passes -/
def node (x : Fin q × Bool × Fin l) : Fin p × Fin l := (endp ends x.1 x.2.1, x.2.2)

lemma mem_pa (a : Arc p q l) (x : Fin q × Bool × Fin l) :
    a ∈ pa ends x ↔ a = aA x.1 ∨ a = aB x.1 x.2.1 x.2.2 ∨ a = aC (node ends x).1 (node ends x).2 := by
  simp [pa, node]

/-- `S` separates the paths -/
def Sep (S : Finset (Arc p q l)) : Prop :=
  ∀ x y : Fin q × Bool × Fin l, S ∩ pa ends x = S ∩ pa ends y → x = y

lemma pa_inj {x y : Fin q × Bool × Fin l} (h : pa ends x = pa ends y) : x = y := by
  have : aB x.1 x.2.1 x.2.2 ∈ pa ends y := h ▸ (mem_pa ends _ x).2 (Or.inr (Or.inl rfl))
  rw [mem_pa] at this
  rcases this with h1 | h1 | h1
  · simp at h1
  · obtain ⟨a, b, c⟩ := aB_inj.1 h1
    exact Prod.ext a (Prod.ext b c)
  · simp at h1

lemma ident_iff (S : Finset (Arc p q l)) :
    IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S ↔ Sep ends S := by
  rw [xpath_eq]
  constructor
  · intro h x y hxy
    by_contra hne
    have hne' : Digraph.indicator (pa ends x) ≠ Digraph.indicator (pa ends y) := by
      intro h'
      apply hne
      apply pa_inj ends
      ext a
      have := congrFun h' a
      by_cases ha : a ∈ pa ends x <;> by_cases hb : a ∈ pa ends y <;>
        simp_all [Digraph.indicator]
    obtain ⟨a, haS, hd⟩ := h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne'
    have hx := congrArg (a ∈ ·) hxy
    simp only [Finset.mem_inter, haS, true_and, eq_iff_iff] at hx
    apply hd
    simp [Digraph.indicator, hx]
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy : x ≠ y := by rintro rfl; exact hne rfl
    have : S ∩ pa ends x ≠ S ∩ pa ends y := fun h' => hxy (h x y h')
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ S ∩ pa ends x ↔ a ∈ S ∩ pa ends y) := by
      by_contra hc
      push_neg at hc
      exact this (Finset.ext hc)
    simp only [Finset.mem_inter] at ha
    refine ⟨a, ?_, ?_⟩
    · by_contra haS; simp [haS] at ha
    · by_cases h1 : a ∈ pa ends x <;> by_cases h2 : a ∈ pa ends y <;>
        simp_all [Digraph.indicator]

/-! ### The construction -/

variable (S : Finset (Arc p q l))

/-- the paths named by an arc of `E'` in `S` -/
def Nn : Finset (Fin q × Bool × Fin l) :=
  univ.filter (fun x => (aB x.1 x.2.1 x.2.2 : Arc p q l) ∈ S)

/-- `S` without its arcs of `E'` -/
def S0 : Finset (Arc p q l) := S \ (Nn S).image (fun x => (aB x.1 x.2.1 x.2.2 : Arc p q l))

/-- the (edge, end) pairs at `v` whose edge arc `(s, u_e)` is not in `S` -/
def Mv (v : Fin p) : Finset (Fin q × Bool) :=
  univ.filter (fun eb => endp ends eb.1 eb.2 = v ∧ (aA eb.1 : Arc p q l) ∉ S)

/-- all but one of them -/
noncomputable def Rv (v : Fin p) : Finset (Fin q × Bool) :=
  if h : (Mv ends S v).Nonempty then (Mv ends S v).erase h.choose else ∅

/-- the edges whose arc `(s, u_e)` is added -/
noncomputable def Mp : Finset (Fin q) := univ.biUnion (fun v => (Rv ends S v).image Prod.fst)

/-- the arcs `(v_i, t)` added -/
def Cnew : Finset (Arc p q l) :=
  ((Nn S).filter (fun x => (aC (node ends x).1 (node ends x).2 : Arc p q l) ∉ S)).image
    (fun x => (aC (node ends x).1 (node ends x).2 : Arc p q l))

/-- the new identifying set `S'` -/
noncomputable def Tt : Finset (Arc p q l) := S0 S ∪ Cnew ends S ∪ (Mp ends S).image aA

variable {ends S}

lemma mem_Nn {x : Fin q × Bool × Fin l} : x ∈ Nn S ↔ aB x.1 x.2.1 x.2.2 ∈ S := by simp [Nn]

lemma aB_notin_Tt (e : Fin q) (b : Bool) (i : Fin l) : aB e b i ∉ Tt ends S := by
  simp only [Tt, S0, Cnew, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or]
  refine ⟨⟨fun ⟨h1, h2⟩ => h2 ⟨(e, b, i), mem_Nn.2 h1, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨x, _, h⟩; simp at h
  · rintro ⟨x, _, h⟩; simp at h

lemma aA_mem_Tt {e : Fin q} (h : aA e ∈ S) : (aA e : Arc p q l) ∈ Tt ends S := by
  simp only [Tt, S0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  left; left
  exact ⟨h, by rintro ⟨x, _, hx⟩; simp at hx⟩

lemma aC_mem_Tt {v : Fin p} {i : Fin l} (h : aC v i ∈ S) : (aC v i : Arc p q l) ∈ Tt ends S := by
  simp only [Tt, S0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  left; left
  exact ⟨h, by rintro ⟨x, _, hx⟩; simp at hx⟩

lemma aC_mem_Tt_of_Nn {x : Fin q × Bool × Fin l} (hx : x ∈ Nn S) :
    aC (node ends x).1 (node ends x).2 ∈ Tt ends S := by
  by_cases h : aC (node ends x).1 (node ends x).2 ∈ S
  · exact aC_mem_Tt h
  · simp only [Tt, Cnew, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    left; right
    exact ⟨x, ⟨hx, h⟩, rfl⟩

lemma S0_sub_Tt : S0 S ⊆ Tt ends S := by
  intro a ha; simp only [Tt, Finset.mem_union]; left; left; exact ha

/-- Two unnamed paths that `S` cannot tell apart by their `E_s`- and `E_i`-arcs are equal. -/
lemma eq_of_sig (hS : Sep ends S) {x y : Fin q × Bool × Fin l} (hx : x ∉ Nn S) (hy : y ∉ Nn S)
    (hA : aA x.1 ∈ S → x.1 = y.1) (hA' : aA y.1 ∈ S → x.1 = y.1)
    (hC : aC (node ends x).1 (node ends x).2 ∈ S → node ends x = node ends y)
    (hC' : aC (node ends y).1 (node ends y).2 ∈ S → node ends x = node ends y) : x = y := by
  apply hS
  rw [mem_Nn] at hx hy
  ext a
  simp only [Finset.mem_inter, mem_pa]
  constructor
  · rintro ⟨haS, h | h | h⟩ <;> subst h
    · exact ⟨haS, Or.inl (by rw [hA haS])⟩
    · exact absurd haS hx
    · exact ⟨haS, Or.inr (Or.inr (by rw [hC haS]))⟩
  · rintro ⟨haS, h | h | h⟩ <;> subst h
    · exact ⟨haS, Or.inl (by rw [hA' haS])⟩
    · exact absurd haS hy
    · exact ⟨haS, Or.inr (Or.inr (by rw [hC' haS]))⟩

lemma Rv_key {v : Fin p} {eb : Fin q × Bool} (h1 : eb ∈ Mv ends S v) (h2 : eb ∉ Rv ends S v) :
    ∃ h : (Mv ends S v).Nonempty, eb = h.choose := by
  have hne : (Mv ends S v).Nonempty := ⟨eb, h1⟩
  refine ⟨hne, ?_⟩
  unfold Rv at h2
  rw [dif_pos hne, Finset.mem_erase] at h2
  by_contra h
  exact h2 ⟨h, h1⟩

lemma endp_inj (hne : ∀ e, (ends e).1 ≠ (ends e).2) {e : Fin q} {b b' : Bool}
    (h : endp ends e b = endp ends e b') : b = b' := by
  cases b <;> cases b' <;> simp only [endp, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
    first | exact absurd h (hne e) | exact absurd h.symm (hne e)

theorem sep_Tt (hne : ∀ e, (ends e).1 ≠ (ends e).2) (hS : Sep ends S) : Sep ends (Tt ends S) := by
  intro x y hxy
  have hmem : ∀ a ∈ Tt ends S, (a ∈ pa ends x ↔ a ∈ pa ends y) := by
    intro a ha
    have := congrArg (a ∈ ·) hxy
    simpa [Finset.mem_inter, ha] using this
  have hA : aA x.1 ∈ Tt ends S → x.1 = y.1 := by
    intro h
    have := (hmem _ h).1 ((mem_pa ends _ x).2 (Or.inl rfl))
    rw [mem_pa] at this
    rcases this with h1 | h1 | h1
    · exact aA_inj.1 h1
    · simp at h1
    · simp at h1
  have hA' : aA y.1 ∈ Tt ends S → x.1 = y.1 := by
    intro h
    have := (hmem _ h).2 ((mem_pa ends _ y).2 (Or.inl rfl))
    rw [mem_pa] at this
    rcases this with h1 | h1 | h1
    · exact (aA_inj.1 h1).symm
    · simp at h1
    · simp at h1
  have hC : aC (node ends x).1 (node ends x).2 ∈ Tt ends S → node ends x = node ends y := by
    intro h
    have := (hmem _ h).1 ((mem_pa ends _ x).2 (Or.inr (Or.inr rfl)))
    rw [mem_pa] at this
    rcases this with h1 | h1 | h1
    · simp at h1
    · simp at h1
    · obtain ⟨a, b⟩ := aC_inj.1 h1; exact Prod.ext a b
  have hC' : aC (node ends y).1 (node ends y).2 ∈ Tt ends S → node ends x = node ends y := by
    intro h
    have := (hmem _ h).2 ((mem_pa ends _ y).2 (Or.inr (Or.inr rfl)))
    rw [mem_pa] at this
    rcases this with h1 | h1 | h1
    · simp at h1
    · simp at h1
    · obtain ⟨a, b⟩ := aC_inj.1 h1; exact Prod.ext a.symm b.symm
  obtain ⟨e, b, i⟩ := x
  obtain ⟨e', b', i'⟩ := y
  simp only [node] at hA hA' hC hC' ⊢
  by_cases hxA : aA e ∈ Tt ends S <;> by_cases hxC : aC (endp ends e b) i ∈ Tt ends S
  · -- (i)
    have h1 := hA hxA
    have h2 := hC hxC
    simp only [Prod.mk.injEq] at h1 h2
    subst h1
    rw [endp_inj hne h2.1, h2.2]
  · -- (ii): same edge, both `E_i`-arcs missing
    have h1 := hA hxA
    subst h1
    have hyC : aC (endp ends e b') i' ∉ Tt ends S := by
      intro h; have := hC' h; simp only [Prod.mk.injEq] at this
      rw [this.1, this.2] at hxC; exact hxC h
    have hxN : (e, b, i) ∉ Nn S := fun h => hxC (aC_mem_Tt_of_Nn h)
    have hyN : (e, b', i') ∉ Nn S := fun h => hyC (aC_mem_Tt_of_Nn h)
    exact eq_of_sig hS hxN hyN (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd (aC_mem_Tt h) hxC) (fun h => absurd (aC_mem_Tt h) hyC)
  · -- (iii): same node `v_i`, both edge arcs missing
    have h2 := hC hxC
    simp only [Prod.mk.injEq] at h2
    obtain ⟨hv, rfl⟩ := h2
    have hyA : aA e' ∉ Tt ends S := by
      intro h; have := hA' h; subst this; exact hxA h
    have hxS : aA e ∉ S := fun h => hxA (aA_mem_Tt h)
    have hyS : aA e' ∉ S := fun h => hyA (aA_mem_Tt h)
    set v := endp ends e b
    have hxM : (e, b) ∈ Mv ends S v := by simp [Mv, hxS, v]
    have hyM : (e', b') ∈ Mv ends S v := by simp [Mv, hyS, hv]
    have notR : ∀ eb : Fin q × Bool, aA eb.1 ∉ Tt ends S → eb ∉ Rv ends S v := by
      intro eb h hR
      apply h
      simp only [Tt, Mp, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      right
      exact ⟨eb.1, ⟨v, eb, hR, rfl⟩, rfl⟩
    obtain ⟨h1, k1⟩ := Rv_key hxM (notR (e, b) hxA)
    obtain ⟨h2, k2⟩ := Rv_key hyM (notR (e', b') hyA)
    have := k1.trans k2.symm
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  · -- (iv): nothing of the two paths is in `S'`
    have hyA : aA e' ∉ Tt ends S := by
      intro h; have := hA' h; subst this; exact hxA h
    have hyC : aC (endp ends e' b') i' ∉ Tt ends S := by
      intro h; have := hC' h; simp only [Prod.mk.injEq] at this
      rw [this.1, this.2] at hxC; exact hxC h
    have hxN : (e, b, i) ∉ Nn S := fun h => hxC (aC_mem_Tt_of_Nn h)
    have hyN : (e', b', i') ∉ Nn S := fun h => hyC (aC_mem_Tt_of_Nn h)
    exact eq_of_sig hS hxN hyN (fun h => absurd (aA_mem_Tt h) hxA)
      (fun h => absurd (aA_mem_Tt h) hyA)
      (fun h => absurd (aC_mem_Tt h) hxC) (fun h => absurd (aC_mem_Tt h) hyC)

end IdentifyControl.VCG

end

-- ===== Solutions/IC45c.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # Claim 4.5: counting -/

namespace IdentifyControl.VCG

open Finset

variable {p q l : ℕ} {ends : Fin q → Fin p × Fin p} {S : Finset (Arc p q l)}

/-- the number of named paths through `v_i` -/
def nvi (ends : Fin q → Fin p × Fin p) (S : Finset (Arc p q l)) (v : Fin p) (i : Fin l) : ℕ := ((Nn S).filter (fun x => node ends x = (v, i))).card

/-- the unnamed paths with no arc in `S` at all -/
def Exc (ends : Fin q → Fin p × Fin p) (S : Finset (Arc p q l)) : Finset (Fin q × Bool × Fin l) :=
  univ.filter (fun x => x ∉ Nn S ∧ (aA x.1 : Arc p q l) ∉ S ∧
    (aC (node ends x).1 (node ends x).2 : Arc p q l) ∉ S)

/-- the paths of `Exc` through `v_i` -/
def evi (ends : Fin q → Fin p × Fin p) (S : Finset (Arc p q l)) (v : Fin p) (i : Fin l) : ℕ := ((Exc ends S).filter (fun x => node ends x = (v, i))).card

/-- `1` if an arc `(v_i, t)` is added, else `0` -/
def ind (ends : Fin q → Fin p × Fin p) (S : Finset (Arc p q l)) (v : Fin p) (i : Fin l) : ℕ :=
  if (aC v i : Arc p q l) ∉ S ∧ 0 < nvi ends S v i then 1 else 0

lemma card_S : S.card = (S0 S).card + (Nn S).card := by
  have hsub : (Nn S).image (fun x => (aB x.1 x.2.1 x.2.2 : Arc p q l)) ⊆ S := by
    intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact mem_Nn.1 hx
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_image_of_injective] at this
  · rw [S0]; omega
  · intro x y h
    obtain ⟨a, b, c⟩ := aB_inj.1 h
    exact Prod.ext a (Prod.ext b c)

lemma card_Rv (v : Fin p) : (Rv ends S v).card = (Mv ends S v).card - 1 := by
  unfold Rv
  split_ifs with h
  · exact Finset.card_erase_of_mem h.choose_spec
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

lemma card_Mp : (Mp ends S).card ≤ ∑ v, ((Mv ends S v).card - 1) := by
  unfold Mp
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun v _ => ?_)
  exact (Finset.card_image_le).trans (card_Rv v).le

lemma card_N : (Nn S).card = ∑ v, ∑ i, nvi ends S v i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := node ends) (t := univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  rw [Fintype.sum_prod_type]
  rfl

lemma card_Cnew : (Cnew ends S).card ≤ ∑ v, ∑ i, ind ends S v i := by
  let Pairs : Finset (Fin p × Fin l) :=
    univ.filter (fun vi => (aC vi.1 vi.2 : Arc p q l) ∉ S ∧ 0 < nvi ends S vi.1 vi.2)
  have hsub : Cnew ends S ⊆ Pairs.image (fun vi => (aC vi.1 vi.2 : Arc p q l)) := by
    intro a ha
    simp only [Cnew, Finset.mem_image, Finset.mem_filter] at ha
    obtain ⟨x, ⟨hxN, hxS⟩, rfl⟩ := ha
    refine Finset.mem_image.2 ⟨node ends x, ?_, rfl⟩
    simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hxS, Finset.card_pos.2 ⟨x, ?_⟩⟩
    simp [hxN]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : Pairs.card = ∑ v, ∑ i, ind ends S v i := by
    simp only [Pairs, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    rfl
  omega

lemma F1 (hS : Sep ends S) (v : Fin p) (i : Fin l) (_hC : (aC v i : Arc p q l) ∈ S) :
    (Mv ends S v).card ≤ nvi ends S v i + 1 := by
  rw [← Finset.card_filter_add_card_filter_not (s := Mv ends S v)
    (fun eb => (eb.1, eb.2, i) ∈ Nn S)]
  gcongr
  · apply Finset.card_le_card_of_injOn (fun eb => (eb.1, eb.2, i))
    · intro eb heb
      simp only [Finset.mem_coe, Finset.mem_filter, Mv, Finset.mem_univ, true_and] at heb ⊢
      exact ⟨heb.2, by simp [node, heb.1.1]⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Mv, Finset.mem_univ, true_and] at ha hb
    have := eq_of_sig (x := (a.1, a.2, i)) (y := (b.1, b.2, i)) hS ha.2 hb.2
      (fun h => absurd h ha.1.2) (fun h => absurd h hb.1.2)
      (fun _ => by simp [node, ha.1.1, hb.1.1]) (fun _ => by simp [node, ha.1.1, hb.1.1])
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 this.2.1

lemma F2 (v : Fin p) (i : Fin l) (hC : (aC v i : Arc p q l) ∉ S) :
    (Mv ends S v).card ≤ nvi ends S v i + evi ends S v i := by
  rw [← Finset.card_filter_add_card_filter_not (s := Mv ends S v)
    (fun eb => (eb.1, eb.2, i) ∈ Nn S)]
  gcongr
  · apply Finset.card_le_card_of_injOn (fun eb => (eb.1, eb.2, i))
    · intro eb heb
      simp only [Finset.mem_coe, Finset.mem_filter, Mv, Finset.mem_univ, true_and] at heb ⊢
      exact ⟨heb.2, by simp [node, heb.1.1]⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  · apply Finset.card_le_card_of_injOn (fun eb => (eb.1, eb.2, i))
    · intro eb heb
      simp only [Finset.mem_coe, Finset.mem_filter, Mv, Finset.mem_univ, true_and] at heb
      simp only [Finset.mem_coe, Finset.mem_filter, Exc, Finset.mem_univ, true_and]
      refine ⟨⟨heb.2, heb.1.2, ?_⟩, by simp [node, heb.1.1]⟩
      simp only [node, heb.1.1]; exact hC
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1

lemma F3 (hS : Sep ends S) : (Exc ends S).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact eq_of_sig hS ha.1 hb.1 (fun h => absurd h ha.2.1) (fun h => absurd h hb.2.1)
    (fun h => absurd h ha.2.2) (fun h => absurd h hb.2.2)

lemma F4 (v : Fin p) : ∑ i, evi ends S v i ≤ (Exc ends S).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := node ends) (t := univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)), Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun v' => ∑ i, evi ends S v' i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

lemma per_vertex (hl : 2 ≤ l) (hS : Sep ends S) (v : Fin p) :
    ∑ i, ind ends S v i + ((Mv ends S v).card - 1) ≤ ∑ i, nvi ends S v i := by
  set m := (Mv ends S v).card
  by_cases hm : m ≤ 1
  · have : m - 1 = 0 := by omega
    rw [this, add_zero]
    apply Finset.sum_le_sum
    intro i _
    unfold ind
    split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  · have hterm : ∀ i, ind ends S v i + (m - 1) ≤ nvi ends S v i + evi ends S v i := by
      intro i
      by_cases hC : (aC v i : Arc p q l) ∈ S
      · have := F1 hS v i hC
        have h0 : ind ends S v i = 0 := by simp [ind, hC]
        omega
      · have := F2 (ends := ends) v i hC
        have h0 : ind ends S v i ≤ 1 := by unfold ind; split_ifs <;> omega
        omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin l))) => hterm i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    have h4 := F4 (ends := ends) (S := S) v
    have h3 := F3 hS
    have h5 : 2 * (m - 1) ≤ l * (m - 1) := Nat.mul_le_mul_right _ hl
    omega

theorem card_Tt (hl : 2 ≤ l) (hS : Sep ends S) : (Tt ends S).card ≤ S.card := by
  have h1 : (Tt ends S).card ≤ (S0 S).card + (Cnew ends S).card + (Mp ends S).card := by
    unfold Tt
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
  have h2 := card_Cnew (ends := ends) (S := S)
  have h3 := card_Mp (ends := ends) (S := S)
  have h4 : ∑ v, ∑ i, ind ends S v i + ∑ v, ((Mv ends S v).card - 1) ≤
      ∑ v, ∑ i, nvi ends S v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => per_vertex hl hS v
  have h5 := card_N (ends := ends) (S := S)
  have h6 := card_S (S := S)
  omega

lemma vc_of_sep {T : Finset (Arc p q l)} (hT : Sep ends T) (hB : AvoidsE' T) (e : Fin q) (i : Fin l) :
    aC (ends e).1 i ∈ T ∨ aC (ends e).2 i ∈ T := by
  by_contra h
  push_neg at h
  have := hT (e, false, i) (e, true, i) (by
    ext a
    simp only [Finset.mem_inter, mem_pa, node, endp, Bool.false_eq_true, if_false, if_true]
    constructor
    · rintro ⟨ha, h1 | h1 | h1⟩
      · exact ⟨ha, Or.inl h1⟩
      · exact absurd (h1 ▸ ha) (hB _ _ _)
      · exact absurd (h1 ▸ ha) h.1
    · rintro ⟨ha, h1 | h1 | h1⟩
      · exact ⟨ha, Or.inl h1⟩
      · exact absurd (h1 ▸ ha) (hB _ _ _)
      · exact absurd (h1 ▸ ha) h.2)
  simp at this

/-- Claim 4.5 (arXiv:2602.16311v1, p. 11 and Appendix A), for l at least 2. -/
theorem claim_4_5_main (hne : ∀ e, (ends e).1 ≠ (ends e).2) (hl : 2 ≤ l)
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧
      IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S' ∧ AvoidsE' S' ∧
      ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S' := by
  rw [ident_iff] at hS
  have hT := sep_Tt hne hS
  have hB : AvoidsE' (Tt ends S) := fun e b i => aB_notin_Tt e b i
  exact ⟨Tt ends S, card_Tt hl hS, (ident_iff ends _).2 hT, hB, fun i e => vc_of_sep hT hB e i⟩

end IdentifyControl.VCG

end

-- ===== Solutions/IC45f.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # Claim 4.5 for every `ℓ`: a one-arc-at-a-time exchange -/

namespace IdentifyControl.VCG

open Finset

variable {p q l : ℕ} {ends : Fin q → Fin p × Fin p}

/-- whether an arc lies in `E'` -/
def isB : Arc p q l → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

lemma isB_aB (e : Fin q) (b : Bool) (i : Fin l) : isB (aB e b i : Arc p q l) = true := rfl

lemma eq_aB_of_isB {a : Arc p q l} (h : isB a = true) : ∃ e b i, a = aB e b i := by
  rcases a with a | (⟨e, b, i⟩ | a)
  · simp [isB] at h
  · exact ⟨e, b, i, rfl⟩
  · simp [isB] at h

/-- the number of arcs of `E'` in `S` -/
def nB (S : Finset (Arc p q l)) : ℕ := (S.filter (fun a => isB a = true)).card

lemma avoids_of_nB {S : Finset (Arc p q l)} (h : nB S = 0) : AvoidsE' S := by
  intro e b i hm
  have : aB e b i ∈ S.filter (fun a => isB a = true) := mem_filter.2 ⟨hm, isB_aB e b i⟩
  rw [nB, card_eq_zero] at h
  rw [h] at this
  simp at this

lemma sep_mono {T T' : Finset (Arc p q l)} (hT : Sep ends T) (h : T ⊆ T') : Sep ends T' := by
  intro x y hxy
  apply hT
  have : T ∩ (T' ∩ pa ends x) = T ∩ (T' ∩ pa ends y) := by rw [hxy]
  rwa [← inter_assoc, ← inter_assoc, inter_eq_left.2 h] at this

/-- a path is determined by its first arc and its middle node -/
lemma path_eq (hne : ∀ e, (ends e).1 ≠ (ends e).2) {x : Fin q × Bool × Fin l} {e : Fin q} {b : Bool}
    {i : Fin l} (h1 : aA e ∈ pa ends x) (h2 : (aC (endp ends e b) i : Arc p q l) ∈ pa ends x) :
    x = (e, b, i) := by
  obtain ⟨e', b', i'⟩ := x
  rw [mem_pa] at h1 h2
  simp only [aA_inj, aA_ne_aB, aA_ne_aC, or_false] at h1
  simp only [aC_ne_aA, aC_ne_aB, aC_inj, false_or, node] at h2
  subst h1
  obtain ⟨h3, h4⟩ := h2
  have := endp_inj hne h3
  subst this; subst h4; rfl

lemma aB_mem_pa {e : Fin q} {b : Bool} {i : Fin l} {x : Fin q × Bool × Fin l}
    (h : (aB e b i : Arc p q l) ∈ pa ends x) : x = (e, b, i) := by
  obtain ⟨e', b', i'⟩ := x
  rw [mem_pa] at h
  simp only [aB_ne_aA, aB_inj, aB_ne_aC, false_or, or_false] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- If `T` separates all pairs of paths other than `x₀` and `T'` separates `x₀` from every other
path, `T ⊆ T'`, then `T'` separates all paths. -/
lemma sep_of_parts {T T' : Finset (Arc p q l)} {x₀ : Fin q × Bool × Fin l}
    (hT : ∀ x y, x ≠ x₀ → y ≠ x₀ → T ∩ pa ends x = T ∩ pa ends y → x = y) (h : T ⊆ T')
    (h0 : ∀ x, T' ∩ pa ends x = T' ∩ pa ends x₀ → x = x₀) : Sep ends T' := by
  intro x y hxy
  by_cases hx : x = x₀
  · subst hx; exact (h0 y hxy.symm).symm
  by_cases hy : y = x₀
  · subst hy; exact h0 x hxy
  apply hT x y hx hy
  have : T ∩ (T' ∩ pa ends x) = T ∩ (T' ∩ pa ends y) := by rw [hxy]
  rwa [← inter_assoc, ← inter_assoc, inter_eq_left.2 h] at this

/-- The exchange step: an arc `(u_e, v_i)` of an identifying set can be traded for at most one arc
outside `E'`. -/
lemma step (hne : ∀ e, (ends e).1 ≠ (ends e).2) {S : Finset (Arc p q l)} (hS : Sep ends S)
    {e : Fin q} {b : Bool} {i : Fin l} (hB : (aB e b i : Arc p q l) ∈ S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧ Sep ends S' ∧ nB S' < nB S := by
  classical
  set x₀ : Fin q × Bool × Fin l := (e, b, i) with hx₀
  set v := endp ends e b with hv
  set T := S.erase (aB e b i) with hTdef
  have hTS : T ⊆ S := erase_subset _ _
  have hBT : (aB e b i : Arc p q l) ∉ T := by simp [hTdef]
  -- `T` still separates every pair of paths other than `x₀`
  have hT : ∀ x y, x ≠ x₀ → y ≠ x₀ → T ∩ pa ends x = T ∩ pa ends y → x = y := by
    intro x y hx hy hxy
    apply hS
    have key : ∀ z, z ≠ x₀ → T ∩ pa ends z = S ∩ pa ends z := by
      intro z hz
      ext a
      simp only [mem_inter, hTdef, mem_erase]
      constructor
      · rintro ⟨⟨_, ha⟩, hz'⟩; exact ⟨ha, hz'⟩
      · rintro ⟨ha, hz'⟩
        refine ⟨⟨?_, ha⟩, hz'⟩
        rintro rfl
        exact hz (aB_mem_pa hz')
    rw [← key x hx, ← key y hy, hxy]
  -- the number of `E'`-arcs drops when we only add arcs outside `E'`
  have hnB : ∀ U : Finset (Arc p q l), (∀ a ∈ U, isB a = false) → nB (T ∪ U) < nB S := by
    intro U hU
    have h1 : (T ∪ U).filter (fun a => isB a = true) = T.filter (fun a => isB a = true) := by
      ext a
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨ha | ha, hb⟩
        · exact ⟨ha, hb⟩
        · rw [hU a ha] at hb; exact absurd hb (by simp)
      · rintro ⟨ha, hb⟩; exact ⟨Or.inl ha, hb⟩
    have h2 : T.filter (fun a => isB a = true) = (S.filter (fun a => isB a = true)).erase (aB e b i) := by
      rw [hTdef, filter_erase]
    rw [nB, nB, h1, h2]
    exact card_erase_lt_of_mem (mem_filter.2 ⟨hB, isB_aB e b i⟩)
  have hcardT : T.card + 1 = S.card := card_erase_add_one hB
  by_cases hAC : (aA e : Arc p q l) ∈ T ∨ (aC v i : Arc p q l) ∈ T
  · -- add the missing one of `(s, u_e)` and `(v_i, t)`
    refine ⟨T ∪ {aA e, aC v i}, ?_, ?_, hnB _ (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> rfl)⟩
    · have : (T ∪ {aA e, aC v i}).card ≤ T.card + 1 := by
        rcases hAC with h | h
        · have : T ∪ {aA e, aC v i} = insert (aC v i) T := by
            ext a; simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro (ha | rfl | rfl)
              · exact Or.inr ha
              · exact Or.inr h
              · exact Or.inl rfl
            · rintro (rfl | ha)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ha
          rw [this]; exact card_insert_le _ _
        · have : T ∪ {aA e, aC v i} = insert (aA e) T := by
            ext a; simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro (ha | rfl | rfl)
              · exact Or.inr ha
              · exact Or.inl rfl
              · exact Or.inr h
            · rintro (rfl | ha)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ha
          rw [this]; exact card_insert_le _ _
      omega
    · refine sep_of_parts hT subset_union_left ?_
      intro x hx
      have hA : (aA e : Arc p q l) ∈ (T ∪ {aA e, aC v i}) ∩ pa ends x := by
        rw [hx]; simp [mem_pa, node, hx₀]
      have hC : (aC v i : Arc p q l) ∈ (T ∪ {aA e, aC v i}) ∩ pa ends x := by
        rw [hx]; simp [mem_pa, node, hx₀, hv]
      exact path_eq hne (mem_inter.1 hA).2 (mem_inter.1 hC).2
  · push Not at hAC
    obtain ⟨hAT, hCT⟩ := hAC
    by_cases hZ : ∃ x₁, x₁ ≠ x₀ ∧ x₁.1 = e ∧ T ∩ pa ends x₁ = ∅
    · -- another path through `u_e` has an empty signature: add `(v_i, t)`
      obtain ⟨x₁, hx₁, hx₁e, hx₁T⟩ := hZ
      refine ⟨T ∪ {aC v i}, ?_, ?_, hnB _ (by intro a ha; simp at ha; subst ha; rfl)⟩
      · have := card_union_le T {aC v i}; rw [card_singleton] at this; omega
      · refine sep_of_parts hT subset_union_left ?_
        intro x hx
        by_contra hxne
        have hCx : (aC v i : Arc p q l) ∈ pa ends x := by
          have : (aC v i : Arc p q l) ∈ (T ∪ {aC v i}) ∩ pa ends x := by
            rw [hx]; simp [mem_pa, node, hx₀, hv]
          exact (mem_inter.1 this).2
        have hxT : T ∩ pa ends x = ∅ := by
          ext a
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro haT hax
          have : a ∈ (T ∪ {aC v i}) ∩ pa ends x₀ := by rw [← hx]; simp [haT, hax]
          rw [mem_inter, mem_pa] at this
          rcases this.2 with rfl | rfl | rfl
          · exact hAT haT
          · exact hBT haT
          · exact hCT haT
        have := hT x x₁ hxne hx₁ (by rw [hxT, hx₁T])
        subst this
        apply hxne
        obtain ⟨e', b', i'⟩ := x
        simp only at hx₁e
        subst hx₁e
        exact path_eq hne (by simp [mem_pa]) hCx
    · -- every other path through `u_e` is already marked: add `(s, u_e)`
      push Not at hZ
      refine ⟨T ∪ {aA e}, ?_, ?_, hnB _ (by intro a ha; simp at ha; subst ha; rfl)⟩
      · have := card_union_le T {aA e}; rw [card_singleton] at this; omega
      · refine sep_of_parts hT subset_union_left ?_
        intro x hx
        by_contra hxne
        have hAx : (aA e : Arc p q l) ∈ pa ends x := by
          have : (aA e : Arc p q l) ∈ (T ∪ {aA e}) ∩ pa ends x := by
            rw [hx]; simp [mem_pa, hx₀]
          exact (mem_inter.1 this).2
        have hxe : x.1 = e := by
          obtain ⟨e', b', i'⟩ := x
          rw [mem_pa] at hAx
          simpa [eq_comm] using hAx
        obtain ⟨a, ha⟩ := hZ x hxne hxe
        obtain ⟨haT, hax⟩ := mem_inter.1 ha
        have : a ∈ (T ∪ {aA e}) ∩ pa ends x₀ := by rw [← hx]; simp [haT, hax]
        rw [mem_inter, mem_pa] at this
        rcases this.2 with rfl | rfl | rfl
        · exact hAT haT
        · exact hBT haT
        · exact hCT haT

/-- iterate the exchange step -/
lemma reduce (hne : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∀ (n : ℕ) (S : Finset (Arc p q l)), nB S = n → Sep ends S →
      ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧ Sep ends S' ∧ AvoidsE' S' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    by_cases h0 : n = 0
    · subst h0; exact ⟨S, le_rfl, hS, avoids_of_nB hn⟩
    · obtain ⟨a, ha⟩ : (S.filter (fun a => isB a = true)).Nonempty := by
        rw [← card_pos]; rw [nB] at hn; omega
      obtain ⟨haS, hab⟩ := mem_filter.1 ha
      obtain ⟨e, b, i, rfl⟩ := eq_aB_of_isB hab
      obtain ⟨S₁, h1, h2, h3⟩ := step hne hS haS
      obtain ⟨S', h4, h5, h6⟩ := ih (nB S₁) (hn ▸ h3) S₁ rfl h2
      exact ⟨S', h4.trans h1, h5, h6⟩

/-- Claim 4.5 (arXiv:2602.16311v1, p. 11 and Appendix A), for every number `ℓ` of copies. -/
theorem claim_4_5_all_main (hne : ∀ e, (ends e).1 ≠ (ends e).2) (S : Finset (Arc p q l))
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧
      IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S' ∧ AvoidsE' S' ∧
      ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S' := by
  rw [ident_iff] at hS
  obtain ⟨S', h1, h2, h3⟩ := reduce hne (nB S) S rfl hS
  exact ⟨S', h1, (ident_iff ends _).2 h2, h3, fun i e => vc_of_sep h2 h3 e i⟩

end IdentifyControl.VCG

end

open IdentifyControl IdentifyControl.VCG

theorem solution {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset (Arc p q l))
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧
      IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S' ∧ AvoidsE' S' ∧
      ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S' :=
  IdentifyControl.VCG.claim_4_5_all_main hne S hS
