-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.lower_bound_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:35:03.112569+00:00
-- url     : https://prove2.me/submissions/8fc67ffd-c006-41ca-a869-49909b350a9b

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting

open Finset SimpleGraph

namespace EvenCountLowerAux

section Template

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma comp_iso_toSubgraph (f : Copy T A) (σ : T ≃g T) :
    (f.comp σ.toCopy).toSubgraph = f.toSubgraph := by
  ext u v
  · simp only [toSubgraph_verts, Copy.coe_comp]
    show u ∈ Set.range (f ∘ σ) ↔ _
    rw [σ.surjective.range_comp]
  · simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom, Copy.comp_apply]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ x, σ y, σ.map_adj_iff.mpr h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_adj_iff.mpr h, by simp, by simp⟩

variable [Fintype W] [Fintype V]

omit [Fintype V] in
lemma fiber_card (f : Copy T A) [Fintype (Copy T A)] [DecidableEq A.Subgraph] :
    #{g : Copy T A | g.toSubgraph = f.toSubgraph} = Nat.card (T ≃g T) := by
  classical
  have hmem : ∀ g : Copy T A, g.toSubgraph = f.toSubgraph → ∀ a, ∃ b, f b = g a := by
    intro g hg a
    have : g a ∈ g.toSubgraph.verts := by rw [toSubgraph_verts]; exact ⟨a, rfl⟩
    rw [hg, toSubgraph_verts] at this
    exact this
  let Φ : (T ≃g T) → {g : Copy T A // g.toSubgraph = f.toSubgraph} :=
    fun σ => ⟨f.comp σ.toCopy, comp_iso_toSubgraph f σ⟩
  have hinj : Function.Injective Φ := by
    intro σ τ h
    ext a
    have := congrArg (fun g : {g : Copy T A // g.toSubgraph = f.toSubgraph} => g.1 a) h
    exact f.injective (by simpa [Φ, Copy.comp_apply] using this)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    choose s hs using hmem g hg
    have sinj : Function.Injective s := by
      intro a b h
      apply g.injective
      simp only [Copy.coe_toHom]
      rw [← hs a, ← hs b, h]
    let e : W ≃ W := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    let σ : T ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change T.Adj (s a) (s b) ↔ T.Adj a b
          rw [← toSubgraph_adj f, hs, hs, ← hg, toSubgraph_adj] }
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext a
    simp [Φ, Copy.comp_apply, σ, e, hs]
  rw [Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma labelled_eq : A.labelledCopyCount T = Nat.card (T ≃g T) * A.copyCount T := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph, labelledCopyCount]
  rw [show Fintype.card (Copy T A) = #(univ : Finset (Copy T A)) from rfl,
    card_eq_sum_card_image Copy.toSubgraph univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact fiber_card f

end Template

open EvenCycleTuran.C4Count in
lemma bip_free (k n : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).Free (bipGraph n (k - 1)) := by
  rintro ⟨f⟩
  set P : Fin n → Prop := fun v => (v : ℕ) < k - 1
  have step : ∀ j (hj : j + 1 < 2 * k), (P (f ⟨j, by omega⟩) ↔ ¬ P (f ⟨j + 1, hj⟩)) := by
    intro j hj
    have hadj : (cycleGraph (2 * k)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    exact f.toHom.map_adj hadj
  have par : ∀ i (hi : i < k), (P (f ⟨2 * i, by omega⟩) ↔ P (f ⟨0, by omega⟩)) ∧
      (P (f ⟨2 * i + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨Iff.rfl, ?_⟩
      have s := step 0 (by omega)
      show P (f ⟨0 + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)
      tauto
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have s1 := step (2 * i + 1) (by omega)
      have s2 := step (2 * i + 2) (by omega)
      have e1 : (⟨2 * (i + 1), by omega⟩ : Fin (2 * k)) = ⟨2 * i + 1 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      have e2 : (⟨2 * (i + 1) + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * i + 2 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      rw [e1, e2]
      constructor <;> tauto
  let g : Fin k → Fin n := fun i =>
    if P (f ⟨0, by omega⟩) then f ⟨2 * i, by omega⟩ else f ⟨2 * i + 1, by omega⟩
  have hle : #(univ : Finset (Fin k)) ≤ #(univ.filter (fun v : Fin n => (v : ℕ) < k - 1)) := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro i _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, g]
      split_ifs with h0
      · exact (par i i.2).1.mpr h0
      · exact (par i i.2).2.mpr h0
    · intro i _ j _ hij
      simp only [g] at hij
      split_ifs at hij
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
  rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hle
  omega

instance finiteAut {N : ℕ} (H : SimpleGraph (Fin N)) : Finite (H ≃g H) :=
  Finite.of_injective (fun e : H ≃g H => e.toEquiv)
    (fun _ _ h => RelIso.ext fun x => congrArg (fun g => g x) h)

/-- Rotation of the cycle. -/
def rot (m : ℕ) (k : Fin (m + 2)) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_addRight, cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Reflection of the cycle. -/
def refl (m : ℕ) (k : Fin (m + 2)) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.subLeft k
  map_rel_iff' := by
    intro a b
    simp only [Equiv.subLeft_apply, cycleGraph_adj, sub_sub_sub_cancel_left]
    tauto

open Fin.CommRing in
lemma cycle_aut (m : ℕ) (hm : 2 ≤ m) :
    2 * (m + 2) ≤ Nat.card (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) := by
  let F : Fin (m + 2) × Bool → (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) :=
    fun p => if p.2 then rot m p.1 else refl m p.1
  have h2 : (2 : Fin (m + 2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hF : Function.Injective F := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    have h0 := congrArg (fun e : cycleGraph (m + 2) ≃g cycleGraph (m + 2) => e 0) h
    have h1 := congrArg (fun e : cycleGraph (m + 2) ≃g cycleGraph (m + 2) => e 1) h
    cases b <;> cases b' <;> simp [F, rot, refl] at h0 h1
    · subst h0; rfl
    · subst h0; exact absurd (by linear_combination h1.symm) h2
    · subst h0; exact absurd (by linear_combination h1) h2
    · subst h0; rfl
  have := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_prod, mul_comm] using this

lemma cyc_adj_iff {m : ℕ} (i j : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj i j ↔ (j = i + 1 ∨ i = j + 1) := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm j, add_comm i]
  tauto

lemma nbr {m : ℕ} {x a : Fin (m + 2)} (h : (cycleGraph (m + 2)).Adj x a) :
    a = x + 1 ∨ a = x - 1 := by
  rcases (cyc_adj_iff x a).mp h with h | h
  · exact Or.inl h
  · exact Or.inr (eq_sub_of_add_eq h.symm)

lemma step_adj {m : ℕ} (i : ℕ) (hi : i + 1 < m + 2) :
    (cycleGraph (m + 2)).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
  pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))

lemma pick {α : Type*} {p q a b y : α} (ha : a = p ∨ a = q) (hb : b = p ∨ b = q)
    (hy : y = p ∨ y = q) (hay : a ≠ y) (hby : b ≠ y) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp_all

lemma aut_ext {m : ℕ} (σ τ : cycleGraph (m + 2) ≃g cycleGraph (m + 2)) (h0 : σ 0 = τ 0)
    (h1 : σ 1 = τ 1) : σ = τ := by
  have key : ∀ i (hi : i + 1 < m + 2),
      σ ⟨i, by omega⟩ = τ ⟨i, by omega⟩ ∧ σ ⟨i + 1, hi⟩ = τ ⟨i + 1, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      have e0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
      have e1 : (⟨0 + 1, hi⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
      rw [e0, e1]
      exact ⟨h0, h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨hy, hx⟩ := ih (by omega)
      refine ⟨hx, ?_⟩
      have ha := nbr (σ.map_adj_iff.mpr (step_adj (i + 1) hi))
      have hb := nbr (τ.map_adj_iff.mpr (step_adj (i + 1) hi))
      have hyσ := nbr (σ.map_adj_iff.mpr (step_adj i (by omega))).symm
      rw [← hx] at hb
      have hay : σ ⟨i + 1 + 1, hi⟩ ≠ σ ⟨i, by omega⟩ := by
        intro h
        have := congrArg Fin.val (σ.injective h)
        simp at this
        omega
      have hby : τ ⟨i + 1 + 1, hi⟩ ≠ σ ⟨i, by omega⟩ := by
        rw [hy]
        intro h
        have := congrArg Fin.val (τ.injective h)
        simp at this
        omega
      exact pick ha hb hyσ hay hby
  ext ⟨v, hv⟩
  cases v with
  | zero => exact congrArg Fin.val (key 0 (by omega)).1
  | succ v => exact congrArg Fin.val (key v hv).2

lemma aut_le (m : ℕ) :
    Nat.card (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) ≤ 2 * (m + 2) := by
  let F : (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) → Fin (m + 2) × Bool :=
    fun σ => (σ 0, decide (σ 1 = σ 0 + 1))
  have a01 : (cycleGraph (m + 2)).Adj 0 1 := (cyc_adj_iff 0 1).mpr (Or.inl (zero_add 1).symm)
  have hF : Function.Injective F := by
    intro σ τ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h0, hb⟩ := h
    refine aut_ext σ τ h0 ?_
    have hσ := nbr (σ.map_adj_iff.mpr a01)
    have hτ := nbr (τ.map_adj_iff.mpr a01)
    by_cases hs : σ 1 = σ 0 + 1
    · have ht : τ 1 = τ 0 + 1 := by simpa [hs] using hb.symm
      rw [hs, ht, h0]
    · have ht : ¬ τ 1 = τ 0 + 1 := by simpa [hs] using hb.symm
      rw [hσ.resolve_left hs, hτ.resolve_left ht, h0]
  have := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_prod, mul_comm] using this

lemma aut_eq (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) = 2 * (m + 2) :=
  le_antisymm (aut_le m) (cycle_aut m hm)

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Labelled cycles as injective closed walks. -/
def walkEquiv (m : ℕ) : Copy (cycleGraph (m + 2)) G ≃
    {f : Fin (m + 2) → V // Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))} where
  toFun g := ⟨g, g.injective, fun i => g.toHom.map_adj ((cyc_adj_iff i (i + 1)).mpr (Or.inl rfl))⟩
  invFun f := ⟨⟨f.1, fun {i j} h => by
    rcases (cyc_adj_iff i j).mp h with rfl | rfl
    · exact f.2.2 i
    · exact (f.2.2 j).symm⟩, f.2.1⟩
  left_inv g := rfl
  right_inv f := rfl

lemma val_succ {m : ℕ} (i : Fin (m + 2)) :
    (i + 1).val = if i.val + 1 < m + 2 then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show (i : ℕ) + 1 = m + 2 by omega, Nat.mod_self]

variable (P : V → Prop) [DecidablePred P] (hG : ∀ u v, G.Adj u v ↔ (P u ↔ ¬ P v))
include hG

lemma walk_iff {m l : ℕ} (hml : m + 2 = 2 * l) (f : Fin (m + 2) → V) :
    (∀ i, G.Adj (f i) (f (i + 1))) ↔ ∀ i : Fin (m + 2), (P (f i) ↔ (i.val % 2 = 0 ↔ P (f 0))) := by
  constructor
  · intro h
    have key : ∀ v (hv : v < m + 2), (P (f ⟨v, hv⟩) ↔ (v % 2 = 0 ↔ P (f 0))) := by
      intro v
      induction v with
      | zero =>
        intro hv
        have e0 : (⟨0, hv⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
        rw [e0]
        simp
      | succ v ih =>
        intro hv
        have e : (⟨v, by omega⟩ : Fin (m + 2)) + 1 = ⟨v + 1, hv⟩ := by
          apply Fin.ext
          rw [val_succ, if_pos (by simpa using hv)]
        have hs := (hG _ _).mp (h ⟨v, by omega⟩)
        rw [e] at hs
        have := ih (by omega)
        have hp : (v + 1) % 2 = 0 ↔ ¬ v % 2 = 0 := by omega
        tauto
    intro i
    exact key i.val i.isLt
  · intro h i
    rw [hG]
    have hi := h i
    have hi1 := h (i + 1)
    have hp : (i + 1).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
      rw [val_succ]
      split_ifs with hc
      · omega
      · omega
    tauto

/-- Labelled cycles starting on the `P` side: an ordered `l`-tuple on each side. -/
def sideEquiv {m l : ℕ} (hml : m + 2 = 2 * l) :
    {f : Fin (m + 2) → V // (Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))) ∧ P (f 0)} ≃
      (Fin l ↪ {v // P v}) × (Fin l ↪ {v // ¬ P v}) where
  toFun f :=
    have hp : ∀ i, P (f.1 i) ↔ i.val % 2 = 0 := fun i => by
      have := (walk_iff G P hG hml f.1).mp f.2.1.2 i
      have := f.2.2
      tauto
    (⟨fun j => ⟨f.1 ⟨2 * j, by have := j.2; omega⟩, (hp _).mpr (by simp)⟩, fun i j hij => by
        have := f.2.1.1 (congrArg Subtype.val hij)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega)⟩,
     ⟨fun j => ⟨f.1 ⟨2 * j + 1, by have := j.2; omega⟩, by rw [hp]; simp⟩, fun i j hij => by
        have := f.2.1.1 (congrArg Subtype.val hij)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega)⟩)
  invFun gh :=
    ⟨fun i => if i.val % 2 = 0 then (gh.1 ⟨i.val / 2, by have := i.2; omega⟩).1
      else (gh.2 ⟨i.val / 2, by have := i.2; omega⟩).1, by
      have pF : ∀ i : Fin (m + 2), P (if i.val % 2 = 0 then (gh.1 ⟨i.val / 2, by have := i.2; omega⟩).1
          else (gh.2 ⟨i.val / 2, by have := i.2; omega⟩).1) ↔ i.val % 2 = 0 := by
        intro i
        split_ifs with h
        · simp [h, (gh.1 _).2]
        · simp [h, (gh.2 _).2]
      have p0 := (pF 0).mpr (by simp)
      refine ⟨⟨?_, (walk_iff G P hG hml _).mpr fun i => by have := pF i; tauto⟩, p0⟩
      intro i j hij
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
        simp only [hi, hj, if_true, if_false] at hij
      · have := gh.1.injective (Subtype.ext hij)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega)
      · exact absurd (hij ▸ (gh.1 _).2) (gh.2 _).2
      · exact absurd (gh.1 _).2 (hij ▸ (gh.2 _).2)
      · have := gh.2.injective (Subtype.ext hij)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega)⟩
  left_inv f := by
    have hp : ∀ i, P (f.1 i) ↔ i.val % 2 = 0 := fun i => by
      have := (walk_iff G P hG hml f.1).mp f.2.1.2 i
      have := f.2.2
      tauto
    apply Subtype.ext
    funext i
    dsimp only
    split_ifs with h
    · exact congrArg f.1 (Fin.ext (by simp; omega))
    · exact congrArg f.1 (Fin.ext (by simp; omega))
  right_inv gh := by
    obtain ⟨g, h⟩ := gh
    refine Prod.ext ?_ ?_ <;> ext j
    · simp only [Function.Embedding.coeFn_mk]
      rw [if_pos (by simp)]
      exact congrArg (fun x => (g x).1) (Fin.ext (by simp))
    · simp only [Function.Embedding.coeFn_mk]
      rw [if_neg (by simp)]
      exact congrArg (fun x => (h x).1) (Fin.ext (by simp; omega))

omit hG in
lemma card_split {α : Type*} [Fintype α] (Q R : α → Prop) :
    Nat.card {x // Q x} = Nat.card {x // Q x ∧ R x} + Nat.card {x // Q x ∧ ¬ R x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

lemma labelled_cyc {m l : ℕ} (hml : m + 2 = 2 * l) : G.labelledCopyCount (cycleGraph (m + 2)) =
    (Fintype.card {v // P v}).descFactorial l * (Fintype.card {v // ¬ P v}).descFactorial l +
      (Fintype.card {v // ¬ P v}).descFactorial l * (Fintype.card {v // P v}).descFactorial l := by
  classical
  have hG' : ∀ u v, G.Adj u v ↔ (¬ P u ↔ ¬ ¬ P v) := by intro u v; rw [hG]; tauto
  unfold labelledCopyCount
  rw [Fintype.card_eq_nat_card, Nat.card_congr (walkEquiv G m), card_split _ (fun f => P (f 0)),
    Nat.card_congr (sideEquiv G P hG hml), Nat.card_congr (sideEquiv G (fun v => ¬ P v) hG' hml)]
  rw [Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  have : Fintype.card {v // ¬ ¬ P v} = Fintype.card {v // P v} := by
    simp only [Fintype.card_subtype, not_not]
  rw [this]

end EvenCountLowerAux

open EvenCountLowerAux in
theorem solution (l k n : ℕ) (hl : 2 ≤ l) (hlk : l < k) (hn : k - 1 ≤ n) :
    EvenCycleTuran.C4Count.CycleFree {2 * k} (EvenCycleTuran.C4Count.bipGraph n (k - 1)) ∧
      2 * l * (EvenCycleTuran.C4Count.bipGraph n (k - 1)).copyCount (cycleGraph (2 * l)) =
        (k - 1).choose l * (n - (k - 1)).choose l * l.factorial * l.factorial := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact bip_free k n (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, 2 * l = m + 2 := ⟨2 * l - 2, by omega⟩
    have hml : m + 2 = 2 * l := hm.symm
    rw [hm]
    have h1 := labelled_eq (T := cycleGraph (m + 2))
      (A := EvenCycleTuran.C4Count.bipGraph n (k - 1))
    rw [aut_eq _ (by omega), labelled_cyc _ (fun v : Fin n => (v : ℕ) < k - 1)
      (fun _ _ => Iff.rfl) hml] at h1
    have c1 : Fintype.card {v : Fin n // (v : ℕ) < k - 1} = k - 1 := by
      rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
    have c2 : Fintype.card {v : Fin n // ¬ (v : ℕ) < k - 1} = n - (k - 1) := by
      rw [Fintype.card_subtype_compl, c1, Fintype.card_fin]
    rw [c1, c2, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at h1
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    linarith
