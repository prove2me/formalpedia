-- Prove2me | solution 1 for Lax689794Proofs.Fun.A1.decompose_run
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:28:03.291737+00:00
-- url     : https://prove2.me/submissions/6e940cc6-785e-4a0d-b5b7-e630f3f3a0d7

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Theorems.hex_3e.hex_09.Thm_Lax689794Proofs_Chars_applyPlan_spec
import Theorems.hex_0d.hex_1d.Thm_Lax689794Proofs_Chars_improveC_correct
import Theorems.hex_83.hex_83.Thm_Lax689794Proofs_Fun_E6b_extractFirst_runs

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Trees.Basic
section SourceModule0

/-!
# Decompositions as inductive rooted trees, nice trees (definitions; the two bridges live in `Trees/Bridge1`, `Trees/Bridge2`)

**Representation decision (PLAN §a).**  All the algorithmic mathematics lives on *inductive rooted trees with
`Finset ℕ` bags* (`RT`), and on *nice trees* (`NT`).  Validity is a recursive predicate (no `SimpleGraph` tree
structure, no node types).  There are exactly two bridges, both proved once and used only at the two ends:

* `RT ↔ Lax228581.Treewidth.TreeDecomposition`   (`hasTreewidthAtMost_iff_rt`)  — the *statement* of the
  concept (`¬ HasTreewidthAtMost` for the negative answer);
* `NT ↔ GraphWords.NiceDecomposition`            (`niceDecomposition_encode`, `niceDecomposition_parse`) — the
  *word format* of input and output.

Every vertex is a natural number; a graph on `Fin n` is lifted along `Fin.val`.
-/

namespace Lax689794Proofs.Trees

open Lax228581.Treewidth

/-! ## rooted decomposition trees -/

namespace RT

mutual
/-- Number of nodes. -/
def size : RT → ℕ
  | node _ ks => 1 + sizeL ks
def sizeL : List RT → ℕ
  | [] => 0
  | k :: ks => size k + sizeL ks
end

end RT

/-! ## nice trees -/

/-! ### The word format (`GraphWords`) -/

end Lax689794Proofs.Trees

end SourceModule0

-- Lax689794Proofs.Trees.Bridge1Rt
section SourceModule1

/-!
# Basic facts about `RT`

Induction principle, membership characterisations of `verts`/`bags`, and unfolding of `Conn`.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
theorem ind_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) : ∀ t, P t
  | .node b ks => h b ks (indL_rec h ks)
theorem indL_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) :
    ∀ ks : List RT, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ ind_rec h k'
    · exact indL_rec h ks k hk
end

theorem ind_pair : (type_of% @ind_rec) ∧ (type_of% @indL_rec) :=
  ⟨@ind_rec, @indL_rec⟩

/-- Induction principle for `RT` (nested through `List`). -/
theorem ind : type_of% @ind_rec := ind_pair.1

mutual
theorem mem_verts_iff : ∀ (t : RT) (x : ℕ), x ∈ t.verts ↔ ∃ X ∈ t.bags, x ∈ X
  | .node b ks, x => by
    simp only [verts, bags, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
    simp only [mem_bagsL_iff ks]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl h
      · obtain ⟨X, hX, hx⟩ := (mem_verts_iff k x).1 h
        exact Or.inr ⟨X, ⟨k, hk, hX⟩, hx⟩
    · rintro (h | ⟨X, ⟨k, hk, hX⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, (mem_verts_iff k x).2 ⟨X, hX, hx⟩⟩
theorem mem_vertsL_iff : ∀ (ks : List RT) (x : ℕ), x ∈ vertsL ks ↔ ∃ k ∈ ks, x ∈ k.verts
  | [], x => by simp [vertsL]
  | k :: ks, x => by
    simp only [vertsL, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
theorem mem_bagsL_iff : ∀ (ks : List RT) (X : Finset ℕ), X ∈ bagsL ks ↔ ∃ k ∈ ks, X ∈ k.bags
  | [], X => by simp [bagsL]
  | k :: ks, X => by
    simp only [bagsL, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [mem_bagsL_iff ks X]
end

mutual
theorem connL_iff : ∀ ks : List RT, ConnL ks ↔ ∀ k ∈ ks, Conn k
  | [] => by simp [ConnL]
  | k :: ks => by
    simp only [ConnL, List.mem_cons, forall_eq_or_imp]
    rw [connL_iff ks]
end

theorem conn_node_iff (b : Finset ℕ) (ks : List RT) :
    Conn (.node b ks) ↔ (∀ k ∈ ks, Conn k) ∧ (∀ k ∈ ks, ∀ v ∈ b, v ∈ verts k → v ∈ rootBag k) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ b) := by
  rw [Conn, connL_iff]

theorem verts_node {x : ℕ} (b : Finset ℕ) (ks : List RT) :
    x ∈ verts (.node b ks) ↔ x ∈ b ∨ ∃ k ∈ ks, x ∈ verts k := by
  simp only [verts, Finset.mem_union, mem_vertsL_iff]

theorem bags_node {X : Finset ℕ} (b : Finset ℕ) (ks : List RT) :
    X ∈ bags (.node b ks) ↔ X = b ∨ ∃ k ∈ ks, X ∈ bags k := by
  simp only [bags, List.mem_cons, mem_bagsL_iff]

theorem root_mem_bags (t : RT) : t.rootBag ∈ t.bags := by
  cases t; simp [rootBag, bags]

end RT

end Lax689794Proofs.Trees

end SourceModule1

-- Lax689794Proofs.Trees.Bridge1Restrict
section SourceModule2

/-!
# Restricting an `RT` to a vertex set

`RT.restrict U t` intersects every bag with `U`; this keeps `Conn`, edges among `U`, and does not increase width.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
/-- Intersect every bag with `U`. -/
def restrict (U : Finset ℕ) : RT → RT
  | .node b ks => .node (b ∩ U) (restrictL U ks)
def restrictL (U : Finset ℕ) : List RT → List RT
  | [] => []
  | k :: ks => restrict U k :: restrictL U ks
end

theorem restrictL_eq (U : Finset ℕ) : ∀ ks : List RT, restrictL U ks = ks.map (restrict U)
  | [] => rfl
  | k :: ks => by simp [restrictL, restrictL_eq U ks]

theorem restrict_node (U : Finset ℕ) (b : Finset ℕ) (ks : List RT) :
    restrict U (.node b ks) = .node (b ∩ U) (ks.map (restrict U)) := by
  simp [restrict, restrictL_eq]

theorem rootBag_restrict (U : Finset ℕ) (t : RT) : (restrict U t).rootBag = t.rootBag ∩ U := by
  cases t; simp [restrict, rootBag]

theorem mem_bags_restrict (U : Finset ℕ) : ∀ (t : RT) (X : Finset ℕ),
    X ∈ (restrict U t).bags ↔ ∃ Y ∈ t.bags, X = Y ∩ U := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro X
    rw [restrict_node, bags_node]
    constructor
    · rintro (rfl | ⟨k, hk, hX⟩)
      · exact ⟨b, (bags_node b ks).2 (Or.inl rfl), rfl⟩
      · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
        obtain ⟨Y, hY, e⟩ := (ih k' hk' X).1 hX
        exact ⟨Y, (bags_node b ks).2 (Or.inr ⟨k', hk', hY⟩), e⟩
    · rintro ⟨Y, hY, rfl⟩
      rcases (bags_node b ks).1 hY with rfl | ⟨k, hk, hY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨restrict U k, List.mem_map.2 ⟨k, hk, rfl⟩, (ih k hk _).2 ⟨Y, hY, rfl⟩⟩

theorem mem_verts_restrict (U : Finset ℕ) (t : RT) (x : ℕ) :
    x ∈ (restrict U t).verts ↔ x ∈ t.verts ∧ x ∈ U := by
  rw [mem_verts_iff, mem_verts_iff]
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨Y, hY, rfl⟩ := (mem_bags_restrict U t X).1 hX
    exact ⟨⟨Y, hY, (Finset.mem_inter.1 hx).1⟩, (Finset.mem_inter.1 hx).2⟩
  · rintro ⟨⟨Y, hY, hx⟩, hxU⟩
    exact ⟨Y ∩ U, (mem_bags_restrict U t _).2 ⟨Y, hY, rfl⟩, Finset.mem_inter.2 ⟨hx, hxU⟩⟩

theorem Conn.restrict (U : Finset ℕ) : ∀ t : RT, t.Conn → (restrict U t).Conn := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro hc
    obtain ⟨hks, h2, h3⟩ := (conn_node_iff b ks).1 hc
    rw [restrict_node, conn_node_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro k' hk'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      exact ih k hk (hks k hk)
    · intro k' hk' x hx hxv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      rw [mem_verts_restrict] at hxv
      rw [rootBag_restrict]
      exact Finset.mem_inter.2 ⟨h2 k hk x (Finset.mem_inter.1 hx).1 hxv.1, hxv.2⟩
    · rw [List.pairwise_map]
      refine h3.imp ?_
      intro k1 k2 h x hx1 hx2
      rw [mem_verts_restrict] at hx1 hx2
      exact Finset.mem_inter.2 ⟨h x hx1.1 hx2.1, hx1.2⟩

theorem Width.restrict {t : RT} {w : ℕ} (U : Finset ℕ) (h : t.Width w) : (restrict U t).Width w := by
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := (mem_bags_restrict U t X).1 hX
  exact le_trans (Finset.card_le_card Finset.inter_subset_left) (h Y hY)

theorem IsTD.restrict {G : SimpleGraph ℕ} {U₀ : Finset ℕ} {t : RT} (h : t.IsTD G U₀) (U : Finset ℕ) :
    (restrict U t).IsTD G (U₀ ∩ U) := by
  refine ⟨?_, ?_, Conn.restrict U t h.conn⟩
  · ext x
    rw [mem_verts_restrict, h.verts_eq, Finset.mem_inter]
  · intro u v huv hu hv
    obtain ⟨X, hX, hu', hv'⟩ := h.edges u v huv (Finset.mem_inter.1 hu).1 (Finset.mem_inter.1 hv).1
    exact ⟨X ∩ U, (mem_bags_restrict U t _).2 ⟨X, hX, rfl⟩,
      Finset.mem_inter.2 ⟨hu', (Finset.mem_inter.1 hu).2⟩,
      Finset.mem_inter.2 ⟨hv', (Finset.mem_inter.1 hv).2⟩⟩

end RT

end Lax689794Proofs.Trees

end SourceModule2

-- Lax689794Proofs.Seq.Stack
section SourceModule3

/-! ### `Lax689794Proofs.Seq.Basic` -/

section

/-!
# Typical sequences (Bodlaender–Kloks, §3): the two reduction operations

Integer sequences are `List ℕ`.  This file defines the two operations of Def. 3.5
(remove a consecutive repetition; the *typical operation*) as one reduction step `Red`,
its reflexive-transitive closure `Reach`, the normal forms `NF` ("no operation possible
any more"), and an index view (`Dup`, `Win`) of the same notions.
-/

namespace Lax689794Proofs.Seq

theorem InR.left (x y : ℕ) : InR x x y := by unfold InR; omega

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

theorem InR.self_iff {z x : ℕ} : InR z x x ↔ z = x := by unfold InR; omega

/-- One reduction step (Def. 3.5): removal of a consecutive repetition, or the typical
operation (delete a non-empty interior all of whose entries lie between its two neighbours). -/
inductive Red : List ℕ → List ℕ → Prop
  | dup (l : List ℕ) (x : ℕ) (r : List ℕ) : Red (l ++ x :: x :: r) (l ++ x :: r)
  | typ (l : List ℕ) (x : ℕ) (m : List ℕ) (y : ℕ) (r : List ℕ) :
      m ≠ [] → (∀ z ∈ m, InR z x y) →
      Red (l ++ x :: (m ++ y :: r)) (l ++ x :: y :: r)

/-- Iterating the operations. -/
abbrev Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen Red

/-- No operation is possible any more. -/
def NF (a : List ℕ) : Prop := ∀ b, ¬ Red a b

theorem Red.length_lt {a b : List ℕ} (h : Red a b) : b.length < a.length := by
  cases h with
  | dup l x r => simp
  | typ l x m y r hm _ =>
    have : 0 < m.length := List.length_pos_iff.mpr hm
    simp; omega

theorem Red.sublist {a b : List ℕ} (h : Red a b) : b.Sublist a := by
  cases h with
  | dup l x r =>
    apply List.Sublist.append_left
    exact (List.Sublist.cons _ (List.Sublist.refl _))
  | typ l x m y r hm _ =>
    apply List.Sublist.append_left
    exact List.Sublist.cons_cons x (List.sublist_append_right _ _)

theorem Reach.sublist {a b : List ℕ} (h : Reach a b) : b.Sublist a := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ hr ih => exact hr.sublist.trans ih

theorem Red.append_left (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (c ++ a) (c ++ b) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup (c ++ l) x r
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ (c ++ l) x m y r hm hz

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

theorem Reach.append_left (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (c ++ a) (c ++ b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_left c)

theorem Reach.append_right (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (a ++ c) (b ++ c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_right c)

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem NF.append_right {a b : List ℕ} (h : NF (a ++ b)) : NF b := fun _ hc =>
  h _ (hc.append_left a)

theorem nf_nil : NF [] := by
  intro b h; have := h.length_lt; simp at this

theorem exists_nf_aux : ∀ (n : ℕ) (a : List ℕ), a.length = n → ∃ b, Reach a b ∧ NF b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : NF a
    · exact ⟨a, Relation.ReflTransGen.refl, h⟩
    · simp only [NF, not_forall, not_not] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨b, hb, hnf⟩ := ih c.length (hn ▸ hc.length_lt) c rfl
      exact ⟨b, Relation.ReflTransGen.head hc hb, hnf⟩

/-- Some normal form is reachable (the operations terminate). -/
theorem exists_nf (a : List ℕ) : ∃ b, Reach a b ∧ NF b := exists_nf_aux _ a rfl

/-! ### The index view -/

/-- Entry `i` of `a` (`0` outside the range). -/
def ent (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

theorem ent_append_left {a : List ℕ} (b : List ℕ) {i : ℕ} (h : i < a.length) :
    ent (a ++ b) i = ent a i := by
  unfold ent; exact List.getD_append _ _ _ _ h

theorem ent_append_right (a : List ℕ) {b : List ℕ} {i : ℕ} (h : a.length ≤ i) :
    ent (a ++ b) i = ent b (i - a.length) := by
  unfold ent; exact List.getD_append_right _ _ _ _ h

@[simp] theorem ent_cons_zero (x : ℕ) (a : List ℕ) : ent (x :: a) 0 = x := by
  simp [ent]

@[simp] theorem ent_cons_succ (x : ℕ) (a : List ℕ) (i : ℕ) : ent (x :: a) (i + 1) = ent a i := by
  simp [ent]

theorem ent_eq_getElem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i = a[i] := by
  unfold ent; exact List.getD_eq_getElem _ _ h

theorem ent_mem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i ∈ a := by
  rw [ent_eq_getElem h]; exact List.getElem_mem h

/-- A repetition at index `k`. -/
def Dup (a : List ℕ) (k : ℕ) : Prop := k + 1 < a.length ∧ ent a k = ent a (k + 1)

/-- A window: indices `k < j` with `j - k ≥ 2` whose interior lies between the endpoints. -/
def Win (a : List ℕ) (k j : ℕ) : Prop :=
  k + 2 ≤ j ∧ j < a.length ∧ ∀ m, k < m → m < j → InR (ent a m) (ent a k) (ent a j)

theorem red_witness {a b : List ℕ} (h : Red a b) : (∃ k, Dup a k) ∨ ∃ k j, Win a k j := by
  cases h with
  | dup l x r =>
    left; refine ⟨l.length, ?_, ?_⟩
    · simp
    · rw [ent_append_right _ (Nat.le_refl _), ent_append_right _ (by omega)]; simp
  | typ l x m y r hm hz =>
    right
    have hmpos : 0 < m.length := List.length_pos_iff.mpr hm
    refine ⟨l.length, l.length + m.length + 1, by omega, by simp; omega, ?_⟩
    intro q hq1 hq2
    have e1 : ent (l ++ x :: (m ++ y :: r)) l.length = x := by
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e2 : ent (l ++ x :: (m ++ y :: r)) (l.length + m.length + 1) = y := by
      rw [ent_append_right _ (by omega)]
      have : l.length + m.length + 1 - l.length = m.length + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e3 : ent (l ++ x :: (m ++ y :: r)) q = ent m (q - l.length - 1) := by
      rw [ent_append_right _ (by omega)]
      have : q - l.length = (q - l.length - 1) + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_left _ (by omega)]; simp
    rw [e1, e2, e3]
    exact hz _ (ent_mem (by omega))

theorem exists_red_of_dup {a : List ℕ} {k : ℕ} (h : Dup a k) : ∃ b, Red a b := by
  obtain ⟨hk, he⟩ := h
  rw [ent_eq_getElem (by omega), ent_eq_getElem hk] at he
  have h1 : a = a.take k ++ a[k] :: a[k] :: a.drop (k + 1 + 1) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), ← he]
  have := Red.dup (a.take k) a[k] (a.drop (k + 1 + 1))
  rw [← h1] at this
  exact ⟨_, this⟩

theorem exists_red_of_win {a : List ℕ} {k j : ℕ} (h : Win a k j) : ∃ b, Red a b := by
  obtain ⟨hkj, hj, hz⟩ := h
  set m := (a.drop (k + 1)).take (j - k - 1) with hm
  have hmlen : m.length = j - k - 1 := by
    rw [hm]; simp; omega
  have hdrop : a.drop (k + 1) = m ++ a.drop j := by
    rw [hm]
    conv_lhs => rw [← List.take_append_drop (j - k - 1) (a.drop (k + 1))]
    rw [List.drop_drop]
    congr 2; omega
  have h1 : a = a.take k ++ ent a k :: (m ++ ent a j :: a.drop (j + 1)) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), hdrop, ent_eq_getElem (by omega),
          List.drop_eq_getElem_cons hj, ent_eq_getElem hj]
  have hm0 : m ≠ [] := by
    intro h0; rw [h0] at hmlen; simp at hmlen; omega
  have hmz : ∀ z ∈ m, InR z (ent a k) (ent a j) := by
    intro z hz'
    rw [hm] at hz'
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz'
    have hu' : u < j - k - 1 := by simp at hu; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [← ent_eq_getElem (by omega)]
    exact hz _ (by omega) (by omega)
  have := Red.typ (a.take k) (ent a k) m (ent a j) (a.drop (j + 1)) hm0 hmz
  rw [← h1] at this
  exact ⟨_, this⟩

theorem nf_iff {a : List ℕ} : NF a ↔ (∀ k, ¬ Dup a k) ∧ ∀ k j, ¬ Win a k j := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
    · obtain ⟨b, hb⟩ := exists_red_of_dup hk; exact h b hb
    · obtain ⟨b, hb⟩ := exists_red_of_win hw; exact h b hb
  · rintro ⟨h1, h2⟩ b hb
    rcases red_witness hb with ⟨k, hk⟩ | ⟨k, j, hw⟩
    · exact h1 k hk
    · exact h2 k j hw

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

section

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

namespace Lax689794Proofs.Seq

/-- Index `i` is a *candidate* for the new entry `y`: everything above it lies between `t_i` and
`y`. -/
def Cand (t : List ℕ) (i y : ℕ) : Prop :=
  ∀ k, i < k → k < t.length → InR (ent t k) (ent t i) y

theorem cand_cons_zero {x : ℕ} {t : List ℕ} {y : ℕ} :
    Cand (x :: t) 0 y ↔ ∀ z ∈ t, InR z x y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
    have := h (u + 1) (by omega) (by simp; omega)
    rw [← ent_eq_getElem hu]; simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ, ent_cons_zero]
    exact h _ (ent_mem (by simp at hk'; omega))

theorem cand_cons_succ {x : ℕ} {t : List ℕ} {i y : ℕ} :
    Cand (x :: t) (i + 1) y ↔ Cand t i y := by
  constructor
  · intro h k hk hk'
    have := h (k + 1) (by omega) (by simp; omega)
    simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ]
    exact h _ (by omega) (by simp at hk'; omega)

theorem cut_spec {t : List ℕ} {y : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) :
    ∃ i, i < t.length ∧ Cand t i y ∧ (∀ i' < i, ¬ Cand t i' y) ∧ cut t y = t.take (i + 1) := by
  induction t with
  | nil => exact absurd rfl h0
  | cons x t0 ih =>
    by_cases h : ∀ z ∈ t0, InR z x y
    · have hc : cut (x :: t0) y = [x] := by
        rw [cut, if_pos h, if_neg]
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hy rfl
      exact ⟨0, by simp, cand_cons_zero.mpr h, fun i' hi' => absurd hi' (by omega), by simp [hc]⟩
    · have hc : cut (x :: t0) y = x :: cut t0 y := by rw [cut, if_neg h]
      have ht0 : t0 ≠ [] := by
        rintro rfl; exact h (by simp)
      have ht0y : t0 ≠ [y] := by
        rintro rfl; exact h (by simp [InR.right])
      obtain ⟨i, hi, hci, hli, hcut⟩ := ih ht0 ht0y
      refine ⟨i + 1, by simp; omega, cand_cons_succ.mpr hci, ?_, ?_⟩
      · intro i' hi'
        cases i' with
        | zero => exact fun hc0 => h (cand_cons_zero.mp hc0)
        | succ i'' => exact fun hc' => hli i'' (by omega) (cand_cons_succ.mp hc')
      · rw [hc, hcut]; simp

theorem push_eq {t : List ℕ} {y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) (hi : i < t.length)
    (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y) : push t y = t.take (i + 1) ++ [y] := by
  obtain ⟨i0, hi0, hc0, hl0, hcut⟩ := cut_spec h0 hy
  have : i = i0 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hl0 i hlt hc
    · exact hl i0 hgt hc0
  subst this
  simp [push, hcut]

theorem push_nil (y : ℕ) : push [] y = [y] := by simp [push, cut]

theorem push_single_self (y : ℕ) : push [y] y = [y] := by simp [push, cut]

theorem push_ne_nil (t : List ℕ) (y : ℕ) : push t y ≠ [] := by simp [push]

theorem push_getLast (t : List ℕ) (y : ℕ) : (push t y).getLast? = some y := by simp [push]

theorem nf_singleton (x : ℕ) : NF [x] := by
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
  · have := hk.1; simp at this
  · have := hw.2.1; have := hw.1; simp at *; omega

/-! ### Entries of `t.take (i+1) ++ [y]` -/

theorem ent_take {t : List ℕ} {n m : ℕ} (h : m < n) : ent (t.take n) m = ent t m := by
  unfold ent
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem ent_top {t : List ℕ} {i y m : ℕ} (hi : i < t.length) (hm : m ≤ i) :
    ent (t.take (i + 1) ++ [y]) m = ent t m := by
  rw [ent_append_left _ (by simp; omega), ent_take (by omega)]

theorem ent_top_new {t : List ℕ} {i y : ℕ} (hi : i < t.length) :
    ent (t.take (i + 1) ++ [y]) (i + 1) = y := by
  have hl : (t.take (i + 1)).length = i + 1 := by simp; omega
  rw [ent_append_right _ (by omega), hl]
  simp

/-! ### `push` preserves normal forms -/

theorem nf_push {t : List ℕ} (ht : NF t) (y : ℕ) : NF (push t y) := by
  by_cases h0 : t = []
  · subst h0; rw [push_nil]; exact nf_singleton y
  by_cases hy : t = [y]
  · subst hy; rw [push_single_self]; exact nf_singleton y
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hp : push t y = t.take (i + 1) ++ [y] := by simp [push, hcut]
  rw [hp]
  have ht' := nf_iff.mp ht
  obtain ⟨hd, hw⟩ := ht'
  have hlen : (t.take (i + 1) ++ [y]).length = i + 2 := by simp; omega
  have e1 : ∀ m ≤ i, ent (t.take (i + 1) ++ [y]) m = ent t m := fun m hm => ent_top hi hm
  have e2 : ent (t.take (i + 1) ++ [y]) (i + 1) = y := ent_top_new hi
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨hk1, hk2⟩ := hk
    rw [hlen] at hk1
    by_cases hki : k + 1 ≤ i
    · rw [e1 k (by omega), e1 (k + 1) hki] at hk2
      exact hd k ⟨by omega, hk2⟩
    · have hk : k = i := by omega
      subst hk
      rw [e1 k le_rfl, e2] at hk2
      by_cases hlt : k + 1 < t.length
      · have := hc (k + 1) (by omega) hlt
        rw [hk2] at this
        have := InR.self_iff.mp this
        exact hd k ⟨hlt, by rw [hk2, this]⟩
      · have hlen1 : t.length = k + 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simp at hk2; exact hy (by rw [hk2])
        · apply hl (k - 1) (by omega)
          intro m hm1 hm2
          have : m = k := by omega
          subst this
          rw [hk2]; exact InR.right _ _
  · obtain ⟨hk1, hj, hwin⟩ := hwin
    rw [hlen] at hj
    by_cases hji : j ≤ i
    · apply hw k j
      refine ⟨hk1, by omega, fun m hm1 hm2 => ?_⟩
      have := hwin m hm1 hm2
      rwa [e1 m (by omega), e1 k (by omega), e1 j hji] at this
    · have hj' : j = i + 1 := by omega
      subst hj'
      apply hl k (by omega)
      intro m hm1 hm2
      by_cases hmi : m ≤ i
      · have := hwin m hm1 (by omega)
        rwa [e1 m hmi, e1 k (by omega), e2] at this
      · have h1 := hc m (by omega) hm2
        have h2 := hwin i (by omega) (by omega)
        rw [e1 i le_rfl, e1 k (by omega), e2] at h2
        unfold InR at *; omega

/-! ### The fixed points of `push` -/

/-- Appending to a normal form that stays a normal form is `push`. -/
theorem push_of_nf {t : List ℕ} {y : ℕ} (h : NF (t ++ [y])) : push t y = t ++ [y] := by
  by_cases h0 : t = []
  · subst h0; simp [push_nil]
  by_cases hy : t = [y]
  · subst hy
    exfalso; exact ((nf_iff.mp h).1 0) ⟨by simp, by simp [ent]⟩
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hin : i = t.length - 1 := by
    by_contra hne
    have hlt : i + 1 < t.length := by omega
    apply (nf_iff.mp h).2 i t.length
    refine ⟨by omega, by simp, fun m hm1 hm2 => ?_⟩
    rw [ent_append_left _ hm2, ent_append_left _ hi, ent_append_right _ (le_refl _)]
    simpa using hc m hm1 hm2
  have : t.length - 1 + 1 = t.length := by omega
  rw [push, hcut, hin, this, List.take_length]

/-- Pushing the current top of a normal form changes nothing. -/
theorem push_of_last {t : List ℕ} {y : ℕ} (ht : NF t) (hlast : t.getLast? = some y) :
    push t y = t := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  by_cases hys : ys = []
  · subst hys; exact push_single_self y
  have h0 : ys ++ [y] ≠ [] := by simp
  have hy : ys ++ [y] ≠ [y] := by simpa using hys
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hn : 1 ≤ ys.length := List.length_pos_iff.mpr hys
  have hlen : (ys ++ [y]).length = ys.length + 1 := by simp
  have hly : ent (ys ++ [y]) ys.length = y := by
    rw [ent_append_right _ (le_refl _)]; simp
  have hin : i = ys.length - 1 := by
    apply le_antisymm
    · by_contra hne
      apply hl (ys.length - 1) (by omega)
      intro k hk1 hk2
      have : k = ys.length := by omega
      subst this; rw [hly]; exact InR.right _ _
    · by_contra hne
      apply (nf_iff.mp ht).2 i ys.length
      refine ⟨by omega, by omega, fun m hm1 hm2 => ?_⟩
      rw [hly]; exact hc m hm1 (by omega)
  have : ys.length - 1 + 1 = ys.length := by omega
  rw [push, hcut, hin, this, List.take_append_of_le_length (le_refl _), List.take_length]

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

theorem push_push {t : List ℕ} (ht : NF t) {y z i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hz : InR z (ent t i) y) : push (push t z) y = push t y := by
  have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
  by_cases htz : t = [z]
  · subst htz; rw [push_single_self]
  obtain ⟨j, hj, hcj, hlj, hcutj⟩ := cut_spec h0 htz
  have hpz : push t z = t.take (j + 1) ++ [z] := by simp [push, hcutj]
  have hlen' : (t.take (j + 1) ++ [z]).length = j + 2 := by simp; omega
  have e1 : ∀ m ≤ j, ent (t.take (j + 1) ++ [z]) m = ent t m := fun m hm => ent_top hj hm
  have e2 : ent (t.take (j + 1) ++ [z]) (j + 1) = z := ent_top_new hj
  have ht'0 : t.take (j + 1) ++ [z] ≠ [] := by
    intro h; rw [h] at hlen'; simp at hlen'
  have ht'y : t.take (j + 1) ++ [z] ≠ [y] := by
    intro h; rw [h] at hlen'; simp at hlen'
  rw [hpz]
  by_cases hij : i ≤ j
  · have hc' : Cand (t.take (j + 1) ++ [z]) i y := by
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [e1 k hkj, e1 i hij]; exact hc k hk1 (by omega)
      · have : k = j + 1 := by omega
        rw [this, e2, e1 i hij]; exact hz
    have hl' : ∀ i' < i, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' hi'
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 := hcand j (by omega) (by omega)
        have h3 := hcand (j + 1) (by omega) (by omega)
        rw [e1 j le_rfl, e1 i' (by omega)] at h2
        rw [e2, e1 i' (by omega)] at h3
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega
  · have hji : j < i := by omega
    have h1 : InR (ent t i) (ent t j) z := hcj i hji hi
    have hzeq : ent t i = z := by
      by_contra hne
      apply hl j hji
      intro k hk1 hk2
      have h2 := hcj k hk1 hk2
      unfold InR at *; omega
    have hij1 : i = j + 1 := by
      by_contra hne
      have hwin : Win t j i := ⟨by omega, hi, fun m hm1 hm2 => by
        have := hcj m hm1 (by omega); rw [hzeq]; exact this⟩
      exact (nf_iff.mp ht).2 j i hwin
    subst hij1
    have hc' : Cand (t.take (j + 1) ++ [z]) (j + 1) y := fun k hk1 hk2 => by omega
    have hl' : ∀ i' < j + 1, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' (by omega)
      intro k hk1 hk2
      have h3 := hcand (j + 1) (by omega) (by omega)
      rw [e2, e1 i' (by omega)] at h3
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 : InR (ent t j) (ent t i') y := by
          by_cases hij' : i' = j
          · subst hij'; exact InR.left _ _
          · have := hcand j (by omega) (by omega)
            rwa [e1 j le_rfl, e1 i' (by omega)] at this
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    have hh : (t.take (j + 1) ++ [z]).take (j + 1 + 1) = t.take (j + 1 + 1) := by
      rw [List.take_of_length_le (by omega), List.take_succ_eq_append_getElem (i := j + 1) (by omega),
        ← ent_eq_getElem (by omega), hzeq]
    rw [hh]

/-! ### Skipping a window -/

theorem foldl_push_inv {t : List ℕ} {x y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hx : InR x (ent t i) y) :
    ∀ (m t' : List ℕ), NF t' → push t' y = push t y → (∀ w ∈ m, InR w x y) →
      NF (m.foldl push t') ∧ push (m.foldl push t') y = push t y := by
  intro m
  induction m with
  | nil => intro t' h1 h2 _; exact ⟨h1, h2⟩
  | cons w m ih =>
    intro t' h1 h2 hm
    have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
    have hlen : (push t y).length = i + 2 := by rw [hpy]; simp; omega
    have ht'0 : t' ≠ [] := by
      rintro rfl; rw [push_nil] at h2; rw [← h2] at hlen; simp at hlen
    have ht'y : t' ≠ [y] := by
      rintro rfl; rw [push_single_self] at h2; rw [← h2] at hlen; simp at hlen
    obtain ⟨i', hi', hc', hl', hcut'⟩ := cut_spec ht'0 ht'y
    have hpy' : push t' y = t'.take (i' + 1) ++ [y] := by simp [push, hcut']
    have htk : t'.take (i' + 1) = t.take (i + 1) := by
      rw [hpy'] at h2; rw [hpy] at h2; exact List.append_cancel_right h2
    have hii : i' = i := by
      have := congrArg List.length htk
      simp at this; omega
    subst hii
    have hent : ent t' i' = ent t i' := by
      have := congrArg (fun l => ent l i') htk
      simp only [ent_take (Nat.lt_succ_self i')] at this
      exact this
    have hw : InR w (ent t' i') y := by
      have := hm w (List.mem_cons_self ..)
      rw [hent]; unfold InR at *; omega
    have hnf' : NF t' := h1
    have hpp := push_push hnf' ht'0 ht'y hi' hc' hl' hw
    refine ih (push t' w) (nf_push h1 w) ?_ (fun w' hw' => hm w' (List.mem_cons_of_mem _ hw'))
    rw [hpp, h2]

theorem foldl_push_window {t : List ℕ} (ht : NF t) {x y : ℕ} (hlast : t.getLast? = some x)
    (m : List ℕ) (hm : ∀ z ∈ m, InR z x y) : (m ++ [y]).foldl push t = push t y := by
  by_cases hty : t = [y]
  · subst hty
    have hx : x = y := by simpa using hlast.symm
    subst hx
    have : ∀ m : List ℕ, (∀ z ∈ m, InR z x x) → (m ++ [x]).foldl push [x] = push [x] x := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons w m ih =>
        intro hm
        have hw : w = x := InR.self_iff.mp (hm w (List.mem_cons_self ..))
        subst hw
        simp only [List.cons_append, List.foldl_cons, push_single_self] at *
        exact ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    exact this m hm
  · have h0 : t ≠ [] := by rintro rfl; simp at hlast
    obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hty
    have hx : InR x (ent t i) y := by
      have hlt : t.length - 1 < t.length := by have := List.length_pos_iff.mpr h0; omega
      have hxe : ent t (t.length - 1) = x := by
        rw [ent_eq_getElem hlt]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
        exact Option.some.inj hlast
      by_cases hin : i = t.length - 1
      · rw [← hin] at hxe; rw [← hxe]; exact InR.left _ _
      · have := hc (t.length - 1) (by omega) hlt
        rwa [hxe] at this
    have := (foldl_push_inv h0 hty hi hc hl hx m t ht rfl hm).2
    rw [List.foldl_append]
    simpa using this

end Lax689794Proofs.Seq

end

end SourceModule3

-- Lax689794Proofs.Seq.Typical
section SourceModule4

/-!
# Lemma 3.2: the typical sequence is uniquely defined

`typical` (a stack algorithm, see `Stack.lean`) computes the *unique* normal form reachable
from `a` by the two operations of Def. 3.5.  The paper's proof is one line ("removability of
`a_k` is preserved by every operation"), which is not literally true at the level of
positions (two equal entries may each be removable, and removing one makes the other
irremovable); the real content is the confluence of the rewriting system, which is proved
here through the invariance of the stack algorithm under every single step
(`typical_red`, using the absorption lemma `push_push`).
-/

namespace Lax689794Proofs.Seq

theorem foldl_push_nf {t : List ℕ} (ht : NF t) (a : List ℕ) : NF (a.foldl push t) := by
  induction a generalizing t with
  | nil => exact ht
  | cons y a ih => exact ih (nf_push ht y)

theorem nf_typical (a : List ℕ) : NF (typical a) := foldl_push_nf nf_nil a

theorem typical_append (a b : List ℕ) : typical (a ++ b) = b.foldl push (typical a) := by
  simp [typical, List.foldl_append]

theorem typical_concat (a : List ℕ) (y : ℕ) : typical (a ++ [y]) = push (typical a) y := by
  simp [typical_append]

@[simp] theorem typical_nil : typical [] = [] := rfl

theorem typical_of_nf {a : List ℕ} (h : NF a) : typical a = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a y ih =>
    rw [typical_concat, ih h.append_left]
    exact push_of_nf h

theorem typical_typical (a : List ℕ) : typical (typical a) = typical a :=
  typical_of_nf (nf_typical a)

theorem typical_ne_nil {a : List ℕ} (h : a ≠ []) : typical a ≠ [] := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton b y _ => rw [typical_concat]; exact push_ne_nil _ _

theorem typical_singleton (x : ℕ) : typical [x] = [x] := by
  have := typical_concat [] x
  rw [List.nil_append, typical_nil, push_nil] at this
  exact this

/-- The stack invariant of one step: the algorithm cannot tell `a` from `b`. -/
theorem typical_red {a b : List ℕ} (h : Red a b) : typical a = typical b := by
  cases h with
  | dup l x r =>
    have e1 : l ++ x :: x :: r = (l ++ [x]) ++ (x :: r) := by simp
    have e2 : l ++ x :: r = (l ++ [x]) ++ r := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) (x :: r), typical_append (l ++ [x]) r]
    simp only [List.foldl_cons]
    rw [push_of_last hnf hlast]
  | typ l x m y r hm hz =>
    have e1 : l ++ x :: (m ++ y :: r) = (l ++ [x]) ++ ((m ++ [y]) ++ r) := by simp
    have e2 : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) ((m ++ [y]) ++ r), typical_append (l ++ [x]) (y :: r),
      List.foldl_append, foldl_push_window hnf hlast m hz]
    simp

theorem typical_reach {a b : List ℕ} (h : Reach a b) : typical a = typical b := by
  induction h with
  | refl => rfl
  | tail _ hr ih => rw [ih, typical_red hr]

/-- The typical sequence is reachable from `a` by the two operations. -/
theorem reach_typical (a : List ℕ) : Reach a (typical a) := by
  obtain ⟨b, hab, hb⟩ := exists_nf a
  have : typical a = b := by rw [typical_reach hab, typical_of_nf hb]
  rw [this]; exact hab

/-- **Lemma 3.2**: any normal form reachable from `a` is `typical a`. -/
theorem eq_typical_of_reach_nf {a b : List ℕ} (h : Reach a b) (hb : NF b) : b = typical a := by
  rw [typical_reach h, typical_of_nf hb]

end Lax689794Proofs.Seq

end SourceModule4

-- Lax689794Proofs.Seq.Ext
section SourceModule5

/-!
# Extensions of integer sequences (Def. 3.6) and Lemma 3.6

`Ext a a'` says `a' ∈ E(a)`: `a'` arises from `a` by repeating every entry at least once.
It is defined by the "stay or move" recursion on `a'` (each entry of `a'` is either another copy
of the current entry of `a`, or the first copy of the next one), which is decidable
(`extB`), and equivalent to the paper's index description `1 = t₁ < … < t_{n+1}` (see
`ext_cons_iff`, the block form).
-/

namespace Lax689794Proofs.Seq

theorem Ext.mem {a w : List ℕ} (h : Ext a w) {x : ℕ} : x ∈ w ↔ x ∈ a := by
  induction w generalizing a with
  | nil => rw [ext_nil_right] at h; subst h; simp
  | cons y w ih =>
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x0 a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · have := ih h; simp at *; tauto
      · have := ih h; simp at *; tauto

/-- **Lemma 3.6**: `a* ∈ E(a) → τ(a*) = τ(a)`. -/
theorem Ext.reach {a w : List ℕ} (h : Ext a w) : Reach w a := by
  induction w generalizing a with
  | nil => rw [ext_nil_right] at h; subst h; exact Relation.ReflTransGen.refl
  | cons y w ih =>
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · have := (ih h).append_left [y]
        exact this.tail (Red.dup [] y a)
      · exact (ih h).append_left [y]

theorem Ext.typical {a w : List ℕ} (h : Ext a w) : typical w = typical a :=
  typical_reach h.reach

/-! ### Uniform stretching -/

/-! ### Lifting along an extension -/

end Lax689794Proofs.Seq

end SourceModule5

-- Lax689794Proofs.Seq.Dom
section SourceModule6

/-! ### `Lax689794Proofs.Seq.Rel` -/

section

/-!
# Entrywise order on sequences

`List.Forall₂ (· ≤ ·) a b` is "`a ≤ b`" of the paper (same length, `a_i ≤ b_i`).  Small helper
lemmas about it.
-/

namespace Lax689794Proofs.Seq

theorem LeSeq.append {a b c d : List ℕ} (h1 : LeSeq a b) (h2 : LeSeq c d) :
    LeSeq (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => simpa using h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem LeSeq.zipWith_add {a b c d : List ℕ} (h1 : LeSeq a b) (h2 : LeSeq c d) :
    LeSeq (List.zipWith (· + ·) a c) (List.zipWith (· + ·) b d) := by
  induction h1 generalizing c d with
  | nil => simp
  | cons hab _ ih =>
    cases h2 with
    | nil => simp
    | cons hcd h2' =>
      simp only [List.zipWith_cons_cons]
      exact List.Forall₂.cons (Nat.add_le_add hab hcd) (ih h2')

theorem leSeq_replicate_left {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, x ≤ z) :
    LeSeq (List.replicate m.length x) m := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

theorem leSeq_replicate_right {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, z ≤ x) :
    LeSeq m (List.replicate m.length x) := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Dom` -/

section

/-!
# The dominance preorder `≺` (Defs 3.7; Lemmas 3.7, 3.9, 3.10; Cor. 3.8, 3.11)

`Dom a b` is `a ≺ b`: there are extensions `a* ∈ E(a)`, `b* ∈ E(b)` of the same length with
`a* ≤ b*`.  `DomEquiv a b` is `a ≡ b`.
-/

namespace Lax689794Proofs.Seq

/-! ### Lemma 3.9 / 3.10 -/

/-- `n` has an extension lying entrywise below `a` (in particular of the length of `a`). -/
def Below (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq n' a

/-- `n` has an extension lying entrywise above `a` (in particular of the length of `a`). -/
def Above (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq a n'

theorem Below.refl (a : List ℕ) : Below a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Above.refl (a : List ℕ) : Above a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Below.trans {a b c : List ℕ} (h1 : Below a b) (h2 : Below b c) : Below a c := by
  obtain ⟨b', hb', hba⟩ := h1
  obtain ⟨c', hc', hcb⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift hb' hcb
  exact ⟨x, hc'.trans hx, LeSeq.trans hxb hba⟩

theorem Above.trans {a b c : List ℕ} (h1 : Above a b) (h2 : Above b c) : Above a c := by
  obtain ⟨b', hb', hab⟩ := h1
  obtain ⟨c', hc', hbc⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift (R := fun p q => q ≤ p) hb' hbc.flip'
  exact ⟨x, hc'.trans hx, LeSeq.trans hab (LeSeq.flip hxb)⟩

theorem Below.append {a1 a2 b1 b2 : List ℕ} (h1 : Below a1 b1) (h2 : Below a2 b2) :
    Below (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Above.append {a1 a2 b1 b2 : List ℕ} (h1 : Above a1 b1) (h2 : Above a2 b2) :
    Above (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Below.dom {a n : List ℕ} (h : Below a n) : Dom n a :=
  let ⟨n', hn', hle⟩ := h
  ⟨n', a, hn', Ext.refl a, hle⟩

theorem Above.dom {a n : List ℕ} (h : Above a n) : Dom a n :=
  let ⟨n', hn', hle⟩ := h
  ⟨a, n', Ext.refl a, hn', hle⟩

/-- The interior of a window lies between its ends: the window is `≡` to its two ends, from
below. -/
theorem below_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Below (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega

theorem above_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Above (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega

/-- **Lemma 3.9** (one operation): the result of an operation has an extension below `a` and
one above `a`, of the length of `a`; hence `a' ≡ a`. -/
theorem below_of_red {a b : List ℕ} (h : Red a b) : Below a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Below.append (Below.refl l) (Below.append (below_window hz) (Below.refl r))
    simpa using this

theorem above_of_red {a b : List ℕ} (h : Red a b) : Above a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Above.append (Above.refl l) (Above.append (above_window hz) (Above.refl r))
    simpa using this

theorem below_of_reach {a b : List ℕ} (h : Reach a b) : Below a b := by
  induction h with
  | refl => exact Below.refl _
  | tail _ hr ih => exact ih.trans (below_of_red hr)

theorem above_of_reach {a b : List ℕ} (h : Reach a b) : Above a b := by
  induction h with
  | refl => exact Above.refl _
  | tail _ hr ih => exact ih.trans (above_of_red hr)

/-- **Lemma 3.10**: `τ(a)` has an extension of the length of `a` below `a` and one above `a`. -/
theorem below_typical (a : List ℕ) : Below a (typical a) := below_of_reach (reach_typical a)

theorem above_typical (a : List ℕ) : Above a (typical a) := above_of_reach (reach_typical a)

/-- **Lemma 3.10**: `τ(a) ≡ a`. -/
theorem domEquiv_typical (a : List ℕ) : DomEquiv (typical a) a :=
  ⟨(below_typical a).dom, (above_typical a).dom⟩

/-- **Corollary 3.11**: `a ≺ b ↔ τ(a) ≺ τ(b)`. -/
theorem dom_typical_iff {a b : List ℕ} : Dom a b ↔ Dom (typical a) (typical b) := by
  constructor
  · intro h
    exact ((domEquiv_typical a).1.trans h).trans (domEquiv_typical b).2
  · intro h
    exact ((domEquiv_typical a).2.trans h).trans (domEquiv_typical b).1

/-- Extensions are equivalent (Lemma 3.9 for repetitions). -/
theorem domEquiv_of_ext {a a' : List ℕ} (h : Ext a a') : DomEquiv a' a :=
  ⟨⟨a', a', Ext.refl a', h, LeSeq.refl _⟩, ⟨a', a', h, Ext.refl a', LeSeq.refl _⟩⟩

/-! ### `≺` is decidable: the alignment recursion

`domB (x :: a) (y :: b)` walks a monotone lattice path: the current entries must satisfy
`x ≤ y`, and then either both sequences end, or one of them advances, or both do. -/

end Lax689794Proofs.Seq

end

end SourceModule6

-- Lax689794Proofs.Chars.Defs
section SourceModule7

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## the characteristic trees -/

namespace CT

theorem norm_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : norm (node S y ks) = normNode S y (normL ks) := rfl

/-! ### join -/

/-! ### introduce -/

/-! ### dominance -/

/-! ### well-formed characteristics -/

end CT

end Lax689794Proofs.Chars

/-! ## the characteristic of a real rooted decomposition -/

end SourceModule7

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

theorem typical_append_typical_left (a b : List ℕ) :
    typical (a ++ b) = typical (typical a ++ b) :=
  typical_reach ((reach_typical a).append_right b)

theorem typical_append_typical_right (a b : List ℕ) :
    typical (a ++ b) = typical (a ++ typical b) :=
  typical_reach ((reach_typical b).append_left a)

/-- **Lemma 3.19**: `a' ≺ a` and `b' ≺ b` ⟹ `∘a'b' ≺ ∘ab`. -/
theorem Dom.append {a b a' b' : List ℕ} (h1 : Dom a' a) (h2 : Dom b' b) :
    Dom (a' ++ b') (a ++ b) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  obtain ⟨u, v, hu, hv, huv⟩ := h2
  exact ⟨x ++ u, y ++ v, hx.append hu, hy.append hv, hxy.append huv⟩

/-! ### Splits (Def. 3.10) -/

/-- A split of the first type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_f..a_n)` (`1 ≤ f ≤ n`). -/
def Split1 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f ≤ a.length ∧ d1 = a.take f ∧ d2 = a.drop (f - 1)

/-- A split of the second type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_{f+1}..a_n)` (`1 ≤ f < n`, so that
`δ₂` is a sequence). -/
def Split2 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f < a.length ∧ d1 = a.take f ∧ d2 = a.drop f

/-- The splits of the first type, as a finite set. -/
def splits1 (a : List ℕ) : Finset (List ℕ × List ℕ) :=
  (Finset.Icc 1 a.length).image (fun f => (a.take f, a.drop (f - 1)))

/-- The splits of the second type, as a finite set. -/
def splits2 (a : List ℕ) : Finset (List ℕ × List ℕ) :=
  (Finset.Ico 1 a.length).image (fun f => (a.take f, a.drop f))

/-- All splits of `a` (both types). -/
def splits (a : List ℕ) : Finset (List ℕ × List ℕ) := splits1 a ∪ splits2 a

theorem mem_splits1 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits1 a ↔ Split1 a d1 d2 := by
  unfold splits1 Split1
  simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits2 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits2 a ↔ Split2 a d1 d2 := by
  unfold splits2 Split2
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits {a d1 d2 : List ℕ} :
    (d1, d2) ∈ splits a ↔ Split1 a d1 d2 ∨ Split2 a d1 d2 := by
  unfold splits; rw [Finset.mem_union, mem_splits1, mem_splits2]

/-! ### Lemma 3.20 -/

/-- Cutting an extension after the block of the first `f` entries. -/
theorem ext_cut : ∀ {t a : List ℕ} (f : ℕ), Ext t a →
    ∃ a1 a2, a = a1 ++ a2 ∧ Ext (t.take f) a1 ∧ Ext (t.drop f) a2 := by
  intro t
  induction t with
  | nil =>
    intro a f h
    rw [ext_nil_iff] at h; subst h
    exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x t ih =>
    intro a f h
    cases f with
    | zero => exact ⟨[], a, rfl, by simp, by simpa using h⟩
    | succ f =>
      obtain ⟨p, a0, rfl, ha0⟩ := ext_cons_iff.mp h
      obtain ⟨a1, a2, rfl, h1, h2⟩ := ih f ha0
      refine ⟨List.replicate (p + 1) x ++ a1, a2, by simp, ?_, by simpa using h2⟩
      rw [List.take_succ_cons]
      exact ext_cons_iff.mpr ⟨p, a1, rfl, h1⟩

/-- The pieces of a split of a normal form are normal forms. -/
theorem nf_of_split {t d1 d2 : List ℕ} (ht : NF t) (h : Split1 t d1 d2 ∨ Split2 t d1 d2) :
    NF d1 ∧ NF d2 := by
  rcases h with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [← List.take_append_drop f t] at ht; exact ht.append_left
    · rw [← List.take_append_drop (f - 1) t] at ht; exact ht.append_right
  · refine ⟨?_, ?_⟩
    · rw [← List.take_append_drop f t] at ht; exact ht.append_left
    · rw [← List.take_append_drop f t] at ht; exact ht.append_right

end Lax689794Proofs.Seq

end SourceModule9

-- Lax689794Proofs.Seq.Symmetry
section SourceModule10

/-!
# Symmetries of `τ` (Althaus–Ziegler (H1), (H3))

* reversal: `typical a.reverse = (typical a).reverse`;
* shift: `typical (a.map (· + c)) = (typical a).map (· + c)` (and the subtraction version).
-/

namespace Lax689794Proofs.Seq

/-! ### Reversal -/

/-! ### Shifting by a constant -/

theorem ent_map_add {a : List ℕ} {c i : ℕ} (h : i < a.length) :
    ent (a.map (· + c)) i = ent a i + c := by
  rw [ent_eq_getElem (by simpa using h), ent_eq_getElem h]; simp

theorem InR.add_iff {z x y c : ℕ} : InR (z + c) (x + c) (y + c) ↔ InR z x y := by
  unfold InR; omega

theorem nf_map_add {a : List ℕ} (c : ℕ) (h : NF a) : NF (a.map (· + c)) := by
  obtain ⟨hd, hw⟩ := nf_iff.mp h
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨h1, h2⟩ := hk
    simp only [List.length_map] at h1
    rw [ent_map_add (by omega), ent_map_add h1] at h2
    exact hd k ⟨h1, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := hwin
    simp only [List.length_map] at h2
    apply hw k j
    refine ⟨h1, h2, fun m hm1 hm2 => ?_⟩
    have := h3 m hm1 hm2
    rw [ent_map_add (by omega), ent_map_add (by omega), ent_map_add h2] at this
    exact InR.add_iff.mp this

theorem Red.map_add {a b : List ℕ} (c : ℕ) (h : Red a b) :
    Red (a.map (· + c)) (b.map (· + c)) := by
  cases h with
  | dup l x r => simpa using Red.dup (l.map (· + c)) (x + c) (r.map (· + c))
  | typ l x m y r hm hz =>
    simpa using Red.typ (l.map (· + c)) (x + c) (m.map (· + c)) (y + c) (r.map (· + c))
      (by simpa using hm) (fun z hz' => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
        exact InR.add_iff.mpr (hz w hw))

theorem Reach.map_add {a b : List ℕ} (c : ℕ) (h : Reach a b) :
    Reach (a.map (· + c)) (b.map (· + c)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.map_add c)

/-- (H3): `τ` commutes with adding a constant. -/
theorem typical_map_add (a : List ℕ) (c : ℕ) :
    typical (a.map (· + c)) = (typical a).map (· + c) :=
  (eq_typical_of_reach_nf ((reach_typical a).map_add c) (nf_map_add c (nf_typical a))).symm

/-- (H3) for subtraction, when the constant is below every entry. -/
theorem typical_map_sub (a : List ℕ) (c : ℕ) (h : ∀ x ∈ a, c ≤ x) :
    typical (a.map (· - c)) = (typical a).map (· - c) := by
  have h1 : (a.map (· - c)).map (· + c) = a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id a]
    apply List.map_congr_left
    intro x hx; simp [Nat.sub_add_cancel (h x hx)]
  have h2 := typical_map_add (a.map (· - c)) c
  rw [h1] at h2
  have h3 : (typical a).map (· - c) = typical (a.map (· - c)) := by
    rw [h2, List.map_map]
    have : ((fun x => x - c) ∘ fun x => x + c) = id := by funext x; simp
    rw [this, List.map_id]
  exact h3.symm

end Lax689794Proofs.Seq

end SourceModule10

-- Lax689794Proofs.Seq.Structure
section SourceModule11

/-!
# Structure of typical sequences (Bodlaender–Kloks, Lemma 3.3)

* `maxOf`, `minOf` and the invariance of the set of upper (lower) bounds under the two
  operations, hence `maxOf (typical a) = maxOf a` (**Lemma 3.3 (i)**);
* the *spiral lemma*: if `NF (u ++ [w])` and `w` is strictly above (below) every entry of `u`,
  then the last entry of `u` is a strict minimum (maximum) of `u`; consequently such a `u` has
  pairwise distinct entries and is uniquely determined by its set of values;
* the *extreme lemma*: a non-empty normal form contains its minimum exactly once or its maximum
  exactly once;
* **Lemma 3.3 (ii)**: `(typical a).length ≤ 2 * maxOf a + 1`.
-/

namespace Lax689794Proofs.Seq

/-! ### Maximum and minimum -/

/-- The maximum entry (`0` for the empty list). -/
def maxOf (a : List ℕ) : ℕ := a.foldr max 0

theorem maxOf_nil : maxOf [] = 0 := rfl

theorem maxOf_cons (x : ℕ) (a : List ℕ) : maxOf (x :: a) = max x (maxOf a) := rfl

theorem le_maxOf {a : List ℕ} {x : ℕ} (h : x ∈ a) : x ≤ maxOf a := by
  induction a with
  | nil => simp at h
  | cons y t ih =>
    rw [maxOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxOf_le {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) : maxOf a ≤ L := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons y t ih =>
    rw [maxOf_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem maxOf_mem {a : List ℕ} (h : a ≠ []) : maxOf a ∈ a := by
  induction a with
  | nil => exact absurd rfl h
  | cons y t ih =>
    rw [maxOf_cons]
    by_cases ht : t = []
    · subst ht; rw [maxOf_nil]; simp
    · rcases max_choice y (maxOf t) with e | e
      · rw [e]; simp
      · rw [e]; exact List.mem_cons_of_mem _ (ih ht)

/-! ### Lemma 3.3 (i): the bounds are invariant -/

theorem Red.upper_iff {a b : List ℕ} (h : Red a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  constructor
  · intro hb
    cases h with
    | dup l x r =>
      intro z hz
      apply hb z
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    | typ l x m y r hm hz =>
      intro z hzm
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      simp only [List.mem_append, List.mem_cons] at hzm
      by_cases hzz : z ∈ m
      · have := hz z hzz
        unfold InR at this; omega
      · apply hb z
        simp only [List.mem_append, List.mem_cons]
        tauto
  · intro ha x hx; exact ha x (h.sublist.subset hx)

theorem Reach.upper_iff {a b : List ℕ} (h : Reach a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hr ih => exact (hr.upper_iff L).trans ih

/-- Every entry of the typical sequence occurs in the original sequence. -/
theorem mem_of_mem_typical {a : List ℕ} {x : ℕ} (h : x ∈ typical a) : x ∈ a :=
  (reach_typical a).sublist.subset h

/-- **Lemma 3.3 (i)**, in the form of bounds. -/
theorem typical_upper_iff (a : List ℕ) (L : ℕ) :
    (∀ x ∈ typical a, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := (reach_typical a).upper_iff L

/-- **Lemma 3.3 (i)**: the maximum is invariant. -/
theorem maxOf_typical (a : List ℕ) : maxOf (typical a) = maxOf a := by
  apply le_antisymm
  · exact maxOf_le ((typical_upper_iff a _).2 fun x hx => le_maxOf hx)
  · exact maxOf_le fun x hx =>
      (typical_upper_iff a (maxOf (typical a))).1 (fun y hy => le_maxOf hy) x hx

/-! ### Windows and repetitions at the level of lists -/

/-! ### The spiral lemma -/

/-! ### Extremes of a normal form -/

/-! ### Lemma 3.3 (ii): the length bound -/

end Lax689794Proofs.Seq

end SourceModule11

-- Lax689794Proofs.Chars.Norm
section SourceModule12

/-!
# The normal form `norm`: basic API and idempotence (work package C1)

* `keep S k` — the kid `k` of a run labelled `S` is *not* junk (a leaf run whose label lies in `S` is junk);
* `normF S y F` — `normNode` as a function of the *filtered* kids (`normNode_eq` is `rfl`);
* `Nf` — the syntactic normal forms; `norm_nf : Nf (norm q)`, `nf_norm : Nf q → norm q = q`, hence `norm_idem`;
* `verts_norm : verts (norm q) = verts q`, `S_norm : (norm q).S = q.S`;
* sorting API (`sortKids` is a stable merge sort on keys).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## `keep`, `normF` -/

/-- The kid survives the pruning (rule (i)). -/
def keep (S : Finset ℕ) (k : CT) : Bool := !(k.isLeaf && decide (k.S ⊆ S))

theorem keep_eq_true_iff {S : Finset ℕ} {k : CT} : keep S k = true ↔ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
  simp [keep, isLeaf]
  tauto

theorem keep_eq_false_iff {S : Finset ℕ} {k : CT} : keep S k = false ↔ (k.kids = [] ∧ k.S ⊆ S) := by
  have := @keep_eq_true_iff S k
  rw [← Bool.not_eq_true, this]; tauto

/-- `normNode` as a function of the filtered kids. -/
def normF (S : Finset ℕ) (y : List ℕ) : List CT → CT
  | [] => node S (y.take 1) []
  | [k] => if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k]
  | ks' => node S y (sortKids S ks')

theorem normF_nil (S : Finset ℕ) (y : List ℕ) : normF S y [] = node S (y.take 1) [] := rfl

theorem normF_single (S : Finset ℕ) (y : List ℕ) (k : CT) :
    normF S y [k] = if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k] := rfl

theorem normF_ge2 (S : Finset ℕ) (y : List ℕ) (a b : CT) (t : List CT) :
    normF S y (a :: b :: t) = node S y (sortKids S (a :: b :: t)) := rfl

theorem normL_eq_map (ks : List CT) : normL ks = ks.map norm := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [normL, ih]

theorem relabelL_eq_map (f : Finset ℕ → Finset ℕ) (ks : List CT) : relabelL f ks = ks.map (relabel f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [relabelL, ih]

theorem norm_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    norm (node S y ks) = normF S y ((ks.map norm).filter (keep S)) := by
  rw [norm_node, normL_eq_map]; rfl

theorem relabel_node (f : Finset ℕ → Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    relabel f (node S y ks) = node (f S) y (ks.map (relabel f)) := by
  simp [relabel, relabelL_eq_map]

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

theorem mem_verts {v : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} :
    v ∈ verts (node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts_node, mem_vertsL]

theorem S_le_verts (k : CT) : k.S ⊆ verts k := by
  cases k; simp [S, verts]

theorem verts_le_of_kid {q k : CT} (h : k ∈ q.kids) : verts k ⊆ verts q := by
  cases q with
  | node S y ks =>
    intro v hv
    exact mem_verts.2 (Or.inr ⟨k, h, hv⟩)

/-! ## the sorting -/

theorem sortKids_perm (S : Finset ℕ) (l : List CT) : (sortKids S l).Perm l := List.mergeSort_perm _ _

theorem mem_sortKids {S : Finset ℕ} {l : List CT} {k : CT} : k ∈ sortKids S l ↔ k ∈ l :=
  (sortKids_perm S l).mem_iff

theorem length_sortKids (S : Finset ℕ) (l : List CT) : (sortKids S l).length = l.length :=
  (sortKids_perm S l).length_eq

theorem sortKids_pairwise (S : Finset ℕ) (l : List CT) :
    (sortKids S l).Pairwise (fun a b => key S a ≤ key S b) := by
  have := List.pairwise_mergeSort (le := fun a b : CT => decide (key S a ≤ key S b))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortKids] using this

theorem sortKids_of_pairwise {S : Finset ℕ} {l : List CT} (h : l.Pairwise (fun a b => key S a ≤ key S b)) :
    sortKids S l = l := by
  unfold sortKids
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem sortKids_ne_nil {S : Finset ℕ} {l : List CT} (h : l ≠ []) : sortKids S l ≠ [] := by
  intro e; apply h
  have := length_sortKids S l; rw [e] at this
  exact List.length_eq_zero_iff.1 this.symm

theorem sortKids_idem (S : Finset ℕ) (l : List CT) : sortKids S (sortKids S l) = sortKids S l :=
  sortKids_of_pairwise (sortKids_pairwise S l)

/-! ## normal forms and idempotence -/

/-- The shape of a normalised kid list below a run labelled `S`. -/
def Shaped (S : Finset ℕ) (ks : List CT) : Prop :=
  ks ≠ [] ∧ (∀ k ∈ ks, ¬ (k.kids = [] ∧ k.S ⊆ S)) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    (2 ≤ ks.length → sortKids S ks = ks)

mutual
/-- Syntactic normal forms. -/
def Nf : CT → Prop
  | node S y ks => NfL ks ∧ (ks = [] → y.length ≤ 1) ∧ (ks ≠ [] → Shaped S ks)
def NfL : List CT → Prop
  | [] => True
  | k :: ks => Nf k ∧ NfL ks
end

theorem NfL_iff {ks : List CT} : NfL ks ↔ ∀ k ∈ ks, Nf k := by
  induction ks with
  | nil => simp [NfL]
  | cons k ks ih => simp [NfL, ih]

theorem normNode_nf (S : Finset ℕ) (y : List ℕ) (K : List CT) (h : ∀ k ∈ K, Nf k) :
    Nf (normF S y (K.filter (keep S))) := by
  have hf : ∀ k ∈ K.filter (keep S), Nf k ∧ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
    intro k hk
    rw [List.mem_filter] at hk
    exact ⟨h k hk.1, keep_eq_true_iff.1 hk.2⟩
  generalize K.filter (keep S) = F at hf
  match F, hf with
  | [], _ =>
    simp only [normF_nil, Nf]
    refine ⟨trivial, fun _ => by simp, fun h => absurd rfl h⟩
  | [k], hf =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hf k (by simp)
    split_ifs with hS
    · -- merge
      obtain ⟨Sk, yk, kk⟩ := k
      simp only [Nf, CT.S] at hk hS hkp
      have hkk : kk ≠ [] := by
        intro e; subst e; exact hkp ⟨rfl, by rw [hS]⟩
      subst hS
      simp only [Nf, CT.kids]
      exact ⟨hk.1, fun e => absurd e hkk, fun _ => hk.2.2 hkk⟩
    · simp only [Nf]
      refine ⟨⟨hk, trivial⟩, fun e => by simp at e, fun _ => ?_⟩
      refine ⟨by simp, by simpa using hkp, ?_, by simp⟩
      intro k' hk'
      have : k = k' := by simpa using hk'
      subst this; exact hS
  | a :: b :: t, hf =>
    rw [normF_ge2]
    simp only [Nf]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨?_, fun e => absurd e hne, fun _ => ?_⟩
    · rw [NfL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).1
    · refine ⟨hne, ?_, ?_, ?_⟩
      · intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).2
      · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
      · intro _; exact sortKids_idem S _

mutual
theorem norm_nf_rec : ∀ q : CT, Nf (norm q)
  | node S y ks => by
    rw [norm_node']
    apply normNode_nf
    have := normL_nf_rec ks
    rw [normL_eq_map, NfL_iff] at this
    exact this
theorem normL_nf_rec : ∀ ks : List CT, NfL (normL ks)
  | [] => trivial
  | k :: ks => ⟨norm_nf_rec k, normL_nf_rec ks⟩
end

/-! ## `norm` keeps the vertices and the root label -/

theorem normF_S (S : Finset ℕ) (y : List ℕ) (F : List CT) : (normF S y F).S = S := by
  match F with
  | [] => rfl
  | [k] => rw [normF_single]; split_ifs <;> rfl
  | a :: b :: t => rfl

theorem S_norm (q : CT) : (norm q).S = q.S := by
  cases q with
  | node S y ks => rw [norm_node']; exact normF_S _ _ _

/-- Pruned kids lie inside the parent's label. -/
theorem verts_le_of_not_keep {S : Finset ℕ} {k : CT} (h : keep S k = false) : verts k ⊆ S := by
  obtain ⟨h1, h2⟩ := keep_eq_false_iff.1 h
  cases k with
  | node Sk yk kk =>
    simp only [CT.kids, CT.S] at h1 h2; subst h1
    simpa [verts, vertsL] using h2

theorem mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : v ∈ verts (normF S y (K.filter (keep S)))) : v ∈ S ∨ ∃ k ∈ K, v ∈ verts k := by
  have hf : ∀ k ∈ K.filter (keep S), k ∈ K := fun k hk => (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hv hf
  match F, hv, hf with
  | [], hv, _ => left; simpa [normF_nil, verts, vertsL] using hv
  | [k], hv, hf =>
    rw [normF_single] at hv
    split_ifs at hv with hS
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; refine ⟨k, hf k (by simp), ?_⟩
        exact verts_le_of_kid (q := k) hk' h
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; simp at hk'; subst hk'; exact ⟨k', hf k' (by simp), h⟩
  | a :: b :: t, hv, hf =>
    rw [normF_ge2] at hv
    rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
    · left; exact h
    · right; rw [mem_sortKids] at hk'; exact ⟨k', hf k' hk', h⟩

theorem mem_verts_of_mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : ∃ k ∈ K, v ∈ verts k) : v ∈ verts (normF S y (K.filter (keep S))) ∨ v ∈ S := by
  obtain ⟨k, hk, hvk⟩ := hv
  by_cases hkeep : keep S k = true
  · left
    have hmem : k ∈ K.filter (keep S) := List.mem_filter.2 ⟨hk, hkeep⟩
    have hf : ∀ k' ∈ K.filter (keep S), True := fun _ _ => trivial
    generalize K.filter (keep S) = F at hmem
    match F, hmem with
    | [], hmem => simp at hmem
    | [k'], hmem =>
      have : k = k' := by simpa using hmem
      subst this
      rw [normF_single]
      split_ifs with hS
      · -- merged: `v ∈ verts k`
        cases k with
        | node Sk yk kk =>
          simp only [CT.S] at hS; subst hS
          rw [mem_verts]; rw [mem_verts] at hvk; exact hvk
      · rw [mem_verts]; right; exact ⟨k, by simp, hvk⟩
    | a :: b :: t, hmem =>
      rw [normF_ge2, mem_verts]; right
      exact ⟨k, mem_sortKids.2 hmem, hvk⟩
  · right
    rw [Bool.not_eq_true] at hkeep
    exact verts_le_of_not_keep hkeep hvk

mutual
theorem verts_norm_rec : ∀ q : CT, verts (norm q) = verts q
  | node S y ks => by
    have ih := vertsL_normL_rec ks
    have hK : ∀ v, (∃ k ∈ ks.map norm, v ∈ verts k) ↔ (∃ k ∈ ks, v ∈ verts k) := by
      intro v; rw [← mem_vertsL, ← mem_vertsL, ← normL_eq_map, ih]
    ext v
    rw [norm_node']
    constructor
    · intro hv
      rcases mem_verts_normF hv with h | h
      · exact mem_verts.2 (Or.inl h)
      · exact mem_verts.2 (Or.inr ((hK v).1 h))
    · intro hv
      have hSv : S ⊆ verts (normF S y ((ks.map norm).filter (keep S))) := by
        have := S_le_verts (normF S y ((ks.map norm).filter (keep S)))
        rwa [normF_S] at this
      rcases mem_verts.1 hv with h | h
      · exact hSv h
      · rcases mem_verts_of_mem_verts_normF ((hK v).2 h) with h' | h'
        · exact h'
        · exact hSv h'
theorem vertsL_normL_rec : ∀ ks : List CT, vertsL (normL ks) = vertsL ks
  | [] => rfl
  | k :: ks => by rw [normL, vertsL, vertsL, verts_norm_rec k, vertsL_normL_rec ks]
end

theorem verts_norm_pair : (type_of% @verts_norm_rec) ∧ (type_of% @vertsL_normL_rec) :=
  ⟨@verts_norm_rec, @vertsL_normL_rec⟩

theorem verts_norm : type_of% @verts_norm_rec := verts_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule12

-- Lax689794Proofs.Chars.JoinShape
section SourceModule13

/-!
# Characteristics through the analysis: `norm (profF f B t) = (analyze B t).charF f` (C3)

The normal form of a profile depends on the *shape and labels* of the tree only; the sizes enter through the exact
sequences of the chains.  We make this precise: for an arbitrary "size function" `f : Finset ℕ → ℕ` on bags,

* `RT.profF f B t` is the profile of `t` with sizes `f X` instead of `|X|`;
* `AR.charF f` reads a characteristic off an analysis with sizes `f (bag)`;
* `norm_profF : norm (profF f B t) = (analyze B t).charF f`.

Since `analyze B t` does not depend on `f`, the characteristics of `t` and of its restrictions (whose sizes are
`|X ∩ U|`) are all read off the *same* analysis.  This is what makes the exact join layer a run-wise statement.
-/

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

mutual
/-- The profile with sizes `f X` (instead of `|X|`). -/
def profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : RT → CT
  | .node X ks => .node (X ∩ B) [f X] (profFL f B ks)
def profFL (f : Finset ℕ → ℕ) (B : Finset ℕ) : List RT → List CT
  | [] => []
  | k :: ks => profF f B k :: profFL f B ks
end

theorem profFL_eq (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ ks : List RT, profFL f B ks = ks.map (profF f B)
  | [] => rfl
  | k :: ks => by simp [profFL, profFL_eq f B ks]

theorem profF_node (f : Finset ℕ → ℕ) (B X : Finset ℕ) (ks : List RT) :
    profF f B (.node X ks) = .node (X ∩ B) [f X] (ks.map (profF f B)) := by
  simp [profF, profFL_eq]

theorem prof_node (B X : Finset ℕ) (ks : List RT) :
    prof B (.node X ks) = .node (X ∩ B) [X.card] (ks.map (prof B)) := by
  have h : ∀ ks : List RT, profL B ks = ks.map (prof B) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [profL, ih]
  simp [prof, h]

theorem prof_eq_profF (B : Finset ℕ) : ∀ t : RT, prof B t = profF Finset.card B t := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [prof_node, profF_node]
    congr 1
    exact List.map_congr_left ih

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## induction on `AR` -/

mutual
theorem AR.ind_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) : ∀ r, P r
  | .run S c ks => h S c ks (AR.indL_rec h ks)
theorem AR.indL_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) :
    ∀ ks : List AR, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ AR.ind_rec h k'
    · exact AR.indL_rec h ks k hk
end

theorem AR.ind_pair : (type_of% @AR.ind_rec) ∧ (type_of% @AR.indL_rec) :=
  ⟨@AR.ind_rec, @AR.indL_rec⟩

theorem AR.ind : type_of% @AR.ind_rec := AR.ind_pair.1

/-! ## `charF` -/

mutual
/-- The characteristic read off an analysis, with sizes `f (bag)` along the chains. -/
def AR.charF (f : Finset ℕ → ℕ) : AR → CT
  | .run S c ks => CT.node S (typical (c.map (fun n => f n.bag))) (AR.charFL f ks)
def AR.charFL (f : Finset ℕ → ℕ) : List AR → List CT
  | [] => []
  | k :: ks => AR.charF f k :: AR.charFL f ks
end

theorem AR.charFL_eq (f : Finset ℕ → ℕ) : ∀ ks : List AR, AR.charFL f ks = ks.map (AR.charF f)
  | [] => rfl
  | k :: ks => by simp [AR.charFL, AR.charFL_eq f ks]

theorem AR.charF_run (f : Finset ℕ → ℕ) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.charF f (.run S c ks) = CT.node S (typical (c.map (fun n => f n.bag))) (ks.map (AR.charF f)) := by
  simp [AR.charF, AR.charFL_eq]

theorem AR.charL_eq : ∀ ks : List AR, AR.charL ks = ks.map AR.char
  | [] => rfl
  | k :: ks => by simp [AR.charL, AR.charL_eq ks]

theorem AR.char_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.char (.run S c ks) = CT.node S (typical (c.map (fun n => n.bag.card))) (ks.map AR.char) := by
  simp [AR.char, AR.charL_eq]

theorem AR.char_eq_charF : ∀ r : AR, AR.char r = AR.charF Finset.card r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.char_run, AR.charF_run]
    congr 1
    exact List.map_congr_left ih

@[simp] theorem AR.S_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).S = r.S := by
  cases r; rfl

theorem AR.isLeaf_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).isLeaf = r.isLeaf := by
  cases r with
  | run S c ks => cases ks <;> simp [AR.charF_run, CT.isLeaf, AR.isLeaf, CT.kids, AR.kids]

theorem AR.keep_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.keep S (AR.charF f r) = !(r.isLeaf && decide (r.S ⊆ S)) := by
  simp [CT.keep, AR.isLeaf_charF]

theorem AR.verts_charF_eq (f g : Finset ℕ → ℕ) : ∀ r : AR, CT.verts (AR.charF f r) = CT.verts (AR.charF g r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.charF_run, AR.charF_run]
    ext v
    rw [CT.mem_verts, CT.mem_verts]
    simp only [List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk) ▸ hv⟩
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk).symm ▸ hv⟩

theorem AR.key_char (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.key S r.char = CT.key S (AR.charF f r) := by
  unfold CT.key
  rw [AR.char_eq_charF, AR.verts_charF_eq Finset.card f]

/-! ## the sorting commutes with `charF` -/

theorem sortAR_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (l : List AR) :
    (sortAR S l).map (AR.charF f) = CT.sortKids S (l.map (AR.charF f)) := by
  unfold sortAR CT.sortKids
  apply List.map_mergeSort
  intro a _ b _
  simp only [AR.key_char f]

/-! ## the case analysis of `analyzeNode` -/

/-- The three cases of `analyzeNode`, as a function of the surviving kids. -/
def mkNode (S X : Finset ℕ) (junk : List RT) : List AR → AR
  | [] => .run S [⟨X, junk⟩] []
  | [k] => if k.S = S then .run S (⟨X, junk⟩ :: k.chain) k.kids else .run S [⟨X, junk⟩] [k]
  | a :: b :: t => .run S [⟨X, junk⟩] (sortAR S (a :: b :: t))

theorem typical_single (z : ℕ) : typical [z] = [z] := by simp [typical, push_nil]

theorem normF_charF (f : Finset ℕ → ℕ) (S X : Finset ℕ) (junk : List RT) :
    ∀ core : List AR, normF S [f X] (core.map (AR.charF f)) = (mkNode S X junk core).charF f := by
  intro core
  match core with
  | [] =>
    simp [normF_nil, mkNode, AR.charF_run, typical_single]
  | [k] =>
    rw [List.map_singleton, normF_single]
    obtain ⟨S', c, ks⟩ := k
    have e1 : (AR.charF f (.run S' c ks)).S = S' := by simp [AR.S_charF, AR.S]
    rw [e1]
    by_cases h : S' = S
    · subst h
      simp only [mkNode, AR.S, if_true, AR.chain, AR.kids, AR.charF_run, List.map_cons, CT.y, CT.kids]
      rw [← typical_append_typical_right [f X] (c.map (fun n => f n.bag))]
      rfl
    · simp [mkNode, AR.S, h, AR.charF_run, typical_single]
  | a :: b :: t =>
    rw [List.map_cons, List.map_cons, normF_ge2]
    simp only [mkNode, AR.charF_run, List.map_cons, List.map_nil, typical_single]
    rw [← List.map_cons, ← List.map_cons, sortAR_charF]

theorem analyzeL_eq (B : Finset ℕ) : ∀ ks : List RT, analyzeL B ks = ks.map (fun k => (k, analyze B k))
  | [] => rfl
  | k :: ks => by simp [analyzeL, analyzeL_eq B ks]

theorem analyze_node (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) = analyzeNode B X (ks.map (fun k => (k, analyze B k))) := by
  simp [analyze, analyzeL_eq]

theorem analyzeNode_eq (B X : Finset ℕ) (kids : List (RT × AR)) :
    analyzeNode B X kids =
      mkNode (X ∩ B) X ((kids.filter (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))).map Prod.fst)
        ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) := by
  unfold analyzeNode
  dsimp only
  generalize ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) = core
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩ <;> rfl

theorem filter_keep_map (f : Finset ℕ → ℕ) (S : Finset ℕ) :
    ∀ L : List (RT × AR), ((L.map (fun p => AR.charF f p.2)).filter (CT.keep S)) =
      ((L.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S)))).map Prod.snd).map (AR.charF f)
  | [] => rfl
  | p :: L => by
    simp only [List.map_cons, List.filter_cons, AR.keep_charF]
    split <;> simp [filter_keep_map f S L, *]

/-- **The characteristic of a profile is read off the analysis.** -/
theorem norm_profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ t : RT, norm (RT.profF f B t) = (analyze B t).charF f := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.profF_node, norm_node', analyze_node, analyzeNode_eq]
    have e1 : (ks.map (RT.profF f B)).map norm = ks.map (fun k => (analyze B k).charF f) := by
      rw [List.map_map]; exact List.map_congr_left (fun k hk => ih k hk)
    rw [e1]
    have e2 : ks.map (fun k => (analyze B k).charF f) =
        (ks.map (fun k => (k, analyze B k))).map (fun p => AR.charF f p.2) := by
      rw [List.map_map]; rfl
    rw [e2, filter_keep_map, normF_charF]

/-- `analyze` computes the characteristic (`RT.char`). -/
theorem char_eq_charF (B : Finset ℕ) (t : RT) : t.char B = (analyze B t).charF Finset.card := by
  unfold RT.char
  rw [RT.prof_eq_profF, norm_profF]

end Lax689794Proofs.Chars

end SourceModule13

-- Lax689794Proofs.Seq.RingSum
section SourceModule14

/-!
# The ring sum `a ⊕ b` (Def. 3.8) and Lemmas 3.12, 3.13, 3.14

`RingSum a b c` says `c ∈ a ⊕ b`: `c = a* + b*` for extensions `a* ∈ E(a)`, `b* ∈ E(b)` of the
same length.
-/

namespace Lax689794Proofs.Seq

/-- Entrywise sum of two sequences (of the same length). -/
abbrev zadd (a b : List ℕ) : List ℕ := List.zipWith (· + ·) a b

/-- `c ∈ a ⊕ b` (Def. 3.8). -/
def RingSum (a b c : List ℕ) : Prop :=
  ∃ a' b', Ext a a' ∧ Ext b b' ∧ a'.length = b'.length ∧ c = zadd a' b'

theorem RingSum.mk {a b a' b' : List ℕ} (h1 : Ext a a') (h2 : Ext b b')
    (h3 : a'.length = b'.length) : RingSum a b (zadd a' b') := ⟨a', b', h1, h2, h3, rfl⟩

/-- Common refinement of two extensions of two sequences of equal length, respecting the base
positions: after further repetition the two extensions have the same length and the sum is an
extension of the sum of the bases. -/
theorem ext_zip : ∀ {a b u v : List ℕ}, Ext a u → Ext b v → a.length = b.length →
    ∃ u' v', Ext u u' ∧ Ext v v' ∧ u'.length = v'.length ∧ Ext (zadd a b) (zadd u' v') := by
  intro a
  induction a with
  | nil =>
    intro b u v hu hv hl
    rw [ext_nil_iff] at hu; subst hu
    have : b = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    rw [ext_nil_iff] at hv; subst hv
    exact ⟨[], [], ext_nil_nil, ext_nil_nil, rfl, ext_nil_nil⟩
  | cons x a ih =>
    intro b u v hu hv hl
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨p, u0, rfl, hu0⟩ := ext_cons_iff.mp hu
      obtain ⟨q, v0, rfl, hv0⟩ := ext_cons_iff.mp hv
      obtain ⟨u0', v0', h1, h2, h3, h4⟩ := ih hu0 hv0 hl
      set N := (p + 1) * (q + 1) with hN
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpN : p + 1 ≤ N := by nlinarith
      have hqN : q + 1 ≤ N := by nlinarith
      refine ⟨List.replicate N x ++ u0', List.replicate N y ++ v0',
        Ext.append (ext_replicate (by omega) hpN) h1,
        Ext.append (ext_replicate (by omega) hqN) h2, by simp [h3], ?_⟩
      have hz : zadd (List.replicate N x ++ u0') (List.replicate N y ++ v0') =
          List.replicate N (x + y) ++ zadd u0' v0' := by
        unfold zadd
        rw [List.zipWith_append (by simp)]
        simp
      rw [hz]
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [hN']
      unfold zadd
      rw [List.zipWith_cons_cons]
      exact ext_cons_iff.mpr ⟨N', zadd u0' v0', by simp, h4⟩

/-- **Lemma 3.13**. -/
theorem RingSum.dom_of_dom {a b a₀ b₀ : List ℕ} (hab : a.length = b.length)
    (ha : Dom a₀ a) (hb : Dom b₀ b) : ∃ y₀, RingSum a₀ b₀ y₀ ∧ Dom y₀ (zadd a b) := by
  obtain ⟨a0', a', h1, h2, h3⟩ := ha
  obtain ⟨b0', b', h4, h5, h6⟩ := hb
  obtain ⟨u', v', hu, hv, hlen, hz⟩ := ext_zip h2 h5 hab
  obtain ⟨x, hx, hxu⟩ := ext_lift hu h3
  obtain ⟨z, hz', hzv⟩ := ext_lift hv h6
  have hlx : x.length = z.length := by
    rw [LeSeq.length_eq hxu, LeSeq.length_eq hzv, hlen]
  refine ⟨zadd x z, ⟨x, z, h1.trans hx, h4.trans hz', hlx, rfl⟩, ?_⟩
  exact ⟨zadd x z, zadd u' v', Ext.refl _, hz, LeSeq.zipWith_add hxu hzv⟩

/-- **Lemma 3.14**: every element of `a ⊕ b` dominates an element of `τ(a) ⊕ τ(b)`. -/
theorem RingSum.dom_typical {a b c : List ℕ} (h : RingSum a b c) :
    ∃ c', RingSum (typical a) (typical b) c' ∧ Dom c' c := by
  obtain ⟨a', b', ha', hb', hl, rfl⟩ := h
  obtain ⟨y₀, hy, hd⟩ := RingSum.dom_of_dom (a := a') (b := b') (a₀ := typical a') (b₀ := typical b')
    hl (domEquiv_typical a').1 (domEquiv_typical b').1
  rw [ha'.typical, hb'.typical] at hy
  exact ⟨y₀, hy, hd⟩

end Lax689794Proofs.Seq

end SourceModule14

-- Lax689794Proofs.Seq.RingTyp
section SourceModule15

/-!
# Lattice paths and the computable ring sum (Lemma 3.15, `ringTyp`)

`pathSums a b` is the finite set of sums along the monotone lattice paths
`(0,0) → (|a|-1,|b|-1)` with steps `(1,0)`, `(0,1)`, `(1,1)` (Althaus–Ziegler, P5).  Every
element of `a ⊕ b` can be shortened (removing repeated pairs) to a path sum without changing the
typical sequence: this is Lemma 3.15, and gives the computable `ringTyp`.
-/

namespace Lax689794Proofs.Seq

/-- Sums along monotone lattice paths. -/
def pathSums : List ℕ → List ℕ → Finset (List ℕ)
  | [], _ => ∅
  | _ :: _, [] => ∅
  | x :: a, y :: b =>
    (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y))
termination_by l1 l2 => l1.length + l2.length

theorem pathSums_cons_cons (x y : ℕ) (a b : List ℕ) :
    pathSums (x :: a) (y :: b) =
      (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y)) := by
  rw [pathSums]

@[simp] theorem pathSums_nil_left (b : List ℕ) : pathSums [] b = ∅ := by
  rw [pathSums]

@[simp] theorem pathSums_nil_right (a : List ℕ) : pathSums a [] = ∅ := by
  cases a <;> simp [pathSums]

theorem mem_pathSums_cons_cons {x y : ℕ} {a b c : List ℕ} :
    c ∈ pathSums (x :: a) (y :: b) ↔
      (a = [] ∧ b = [] ∧ c = [x + y]) ∨
      ∃ p, (p ∈ pathSums a (y :: b) ∨ p ∈ pathSums (x :: a) b ∨ p ∈ pathSums a b) ∧
        c = (x + y) :: p := by
  rw [pathSums_cons_cons]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · split_ifs at h with hc
      · simp at h; exact Or.inl ⟨hc.1, hc.2, h⟩
      · simp at h
    · exact Or.inr ⟨p, by tauto, rfl⟩
  · rintro (⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩)
    · left; rw [if_pos ⟨h1, h2⟩]; simp
    · right; exact ⟨p, by tauto, rfl⟩

/-- Every path sum is an element of `a ⊕ b` of length at most `|a| + |b| - 1`. -/
theorem pathSums_sound : ∀ (n : ℕ) (a b c : List ℕ), a.length + b.length = n →
    c ∈ pathSums a b → RingSum a b c ∧ c.length + 1 ≤ a.length + b.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn hc
    cases a with
    | nil => simp at hc
    | cons x a =>
      cases b with
      | nil => simp at hc
      | cons y b =>
        simp only [List.length_cons] at hn ⊢
        rcases mem_pathSums_cons_cons.mp hc with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨⟨[x], [y], Ext.refl _, Ext.refl _, rfl, rfl⟩, by simp⟩
        · rcases hp with hp | hp | hp
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih (a.length + (y :: b).length)
              (by simp; omega) a (y :: b) p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inr h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inl h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih ((x :: a).length + b.length)
              (by simp; omega) (x :: a) b p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inl h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inr h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih (a.length + b.length)
              (by omega) a b p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inr h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inr h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega

theorem head_of_mem_pathSums {x y : ℕ} {a b c : List ℕ} (h : c ∈ pathSums (x :: a) (y :: b)) :
    ∃ p, c = (x + y) :: p := by
  rcases mem_pathSums_cons_cons.mp h with ⟨_, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact ⟨[], rfl⟩
  · exact ⟨p, rfl⟩

/-- Every extension pair is, after removing repeated pairs, a lattice path. -/
theorem pathSums_complete : ∀ (a₁ : List ℕ) {a b b₁ : List ℕ}, Ext a a₁ → Ext b b₁ →
    a₁.length = b₁.length → a ≠ [] →
    ∃ c', c' ∈ pathSums a b ∧ Ext c' (zadd a₁ b₁) := by
  intro a₁
  induction a₁ with
  | nil =>
    intro a b b₁ h1 h2 h3 ha
    rw [ext_nil_right] at h1; exact absurd h1 ha
  | cons x1 a₁ ih =>
    intro a b b₁ h1 h2 h3 ha
    cases b₁ with
    | nil => simp at h3
    | cons y1 b₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h3
      cases a with
      | nil => exact absurd rfl ha
      | cons x a0 =>
        cases b with
        | nil => exact absurd h2 (by simp)
        | cons y b0 =>
          obtain ⟨rfl, h1'⟩ := ext_cons_cons.mp h1
          obtain ⟨rfl, h2'⟩ := ext_cons_cons.mp h2
          have hz : zadd (x1 :: a₁) (y1 :: b₁) = (x1 + y1) :: zadd a₁ b₁ := rfl
          rw [hz]
          rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
          · -- stay, stay
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 (by simp)
            obtain ⟨p, rfl⟩ := head_of_mem_pathSums hc'
            exact ⟨_, hc', ext_cons_cons.mpr ⟨rfl, Or.inl he⟩⟩
          · -- stay in a, move in b
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 (by simp)
            exact ⟨(x1 + y1) :: c',
              mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inr (Or.inl hc'), rfl⟩),
              ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩
          · -- move in a, stay in b
            have ha0 : a0 ≠ [] := by
              rintro rfl
              rw [ext_nil_iff] at h1'; subst h1'
              have : b₁ = [] := List.length_eq_zero_iff.mp (by simpa using h3.symm)
              subst this
              exact absurd h2' (by simp)
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 ha0
            exact ⟨(x1 + y1) :: c',
              mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inl hc', rfl⟩),
              ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩
          · -- move in both
            by_cases ha0 : a0 = []
            · subst ha0
              rw [ext_nil_iff] at h1'; subst h1'
              have : b₁ = [] := List.length_eq_zero_iff.mp (by simpa using h3.symm)
              subst this
              rw [ext_nil_right] at h2'; subst h2'
              exact ⟨[x1 + y1], mem_pathSums_cons_cons.mpr (Or.inl ⟨rfl, rfl, rfl⟩), Ext.refl _⟩
            · obtain ⟨c', hc', he⟩ := ih h1' h2' h3 ha0
              exact ⟨(x1 + y1) :: c',
                mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inr (Or.inr hc'), rfl⟩),
                ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩

/-- **Lemma 3.15**: an element `c ∈ a ⊕ b` has a representative `c' ∈ a ⊕ b` with the same
typical sequence and `l(c') ≤ l(a) + l(b) - 1` (in fact a lattice-path sum). -/
theorem RingSum.short {a b c : List ℕ} (h : RingSum a b c) (ha : a ≠ []) :
    ∃ c', c' ∈ pathSums a b ∧ RingSum a b c' ∧ typical c' = typical c ∧
      c'.length + 1 ≤ a.length + b.length ∧ Ext c' c := by
  obtain ⟨a', b', h1, h2, h3, rfl⟩ := h
  obtain ⟨c', hc', he⟩ := pathSums_complete a' h1 h2 h3 ha
  obtain ⟨hr, hl⟩ := pathSums_sound _ a b c' rfl hc'
  exact ⟨c', hc', hr, (he.typical).symm, hl, he⟩

/-- The typical sequences of the ring sum, as a computable finite set. -/
def ringTyp (a b : List ℕ) : Finset (List ℕ) := (pathSums a b).image typical

theorem mem_ringTyp {a b c : List ℕ} (ha : a ≠ []) :
    c ∈ ringTyp a b ↔ ∃ c', RingSum a b c' ∧ typical c' = c := by
  unfold ringTyp
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', (pathSums_sound _ a b c' rfl hc').1, rfl⟩
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c'', hc'', -, hty, -⟩ := RingSum.short hc' ha
    exact ⟨c'', hc'', hty⟩

/-- ... and conversely every element of `ringTyp (τ a) (τ b)` is dominated by an element of
`ringTyp a b`. -/
theorem ringTyp_cover_right {a b c' : List ℕ} (ha : a ≠ []) (hc : c' ∈ ringTyp (typical a) (typical b)) :
    ∃ c ∈ ringTyp a b, Dom c c' := by
  obtain ⟨c0, ⟨x, y, hx, hy, hl, rfl⟩, rfl⟩ := (mem_ringTyp (typical_ne_nil ha)).mp hc
  have h1 : Dom a x := ((above_typical a).dom).trans (domEquiv_of_ext hx).2
  have h2 : Dom b y := ((above_typical b).dom).trans (domEquiv_of_ext hy).2
  obtain ⟨y₀, hy₀, hd⟩ := RingSum.dom_of_dom hl h1 h2
  exact ⟨typical y₀, (mem_ringTyp ha).mpr ⟨y₀, hy₀, rfl⟩, dom_typical_iff.mp hd⟩

end Lax689794Proofs.Seq

end SourceModule15

-- Lax689794Proofs.Chars.Lattice
section SourceModule16

/-!
# The lattice dynamic programme `latticeStates` (C3, part 2)

`latticeStates a b` is the state list of the final cell of the DP of `Chars/Defs.lean`: one state per typical ring
sum, with one witnessing lattice path (reversed).  We prove

* `latticeStates_sound / _complete / _nodup`;
* `mem_ringTypList` (the DP computes `ringTyp`);
* `findPath_spec`, `findPath_complete`.

The proof is by a semantic invariant `Cell a b i j C` on the state lists of the cell `(i,j)`; `cell_step` (one
cell), `rowCells_ok` (one row) and `latticeRows_ok` (the rows) establish it.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq CT

/-- A monotone lattice path from `(0,0)` to `(|a|-1,|b|-1)` (steps `(1,0)`, `(0,1)`, `(1,1)`). -/
def IsLatticePath (a b : List ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
    P.IsChain (fun p q => (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1))

/-- The sums along a path. -/
def pathSum (a b : List ℕ) (P : List (ℕ × ℕ)) : List ℕ := P.map (fun p => a.getD p.1 0 + b.getD p.2 0)

/-- One lattice step. -/
def LStep (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

/-- A lattice path from `(0,0)` to `(i,j)`. -/
def PathTo (i j : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (i, j) ∧ P.IsChain LStep

theorem PathTo.snoc {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) {q : ℕ × ℕ} (hq : LStep (i, j) q) :
    PathTo q.1 q.2 (P ++ [q]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simp, ?_⟩
  · rcases P with _ | ⟨p, P⟩
    · simp at h1
    · simpa using h1
  · rw [List.isChain_append]
    refine ⟨h3, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [h2] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    exact hq

theorem pathTo_zero : PathTo 0 0 [(0, 0)] := ⟨rfl, rfl, List.isChain_singleton _⟩

theorem PathTo.split {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) :
    (i = 0 ∧ j = 0 ∧ P = [(0, 0)]) ∨
    ∃ P' p, P = P' ++ [(i, j)] ∧ PathTo p.1 p.2 P' ∧ LStep p (i, j) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat P with rfl | ⟨P', x, rfl⟩
  · simp at h1
  · simp only [List.concat_eq_append] at h1 h2 h3 ⊢
    have hx : x = (i, j) := by simpa using h2
    subst hx
    rcases P' with _ | ⟨p, P''⟩
    · simp at h1
      obtain ⟨rfl, rfl⟩ := h1
      left; exact ⟨rfl, rfl, rfl⟩
    · right
      have hc := (List.isChain_append.1 h3)
      have hl : (p :: P'').getLast? = some ((p :: P'').getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      refine ⟨p :: P'', (p :: P'').getLast (by simp), rfl, ⟨by simpa using h1, ?_, hc.1⟩, ?_⟩
      · rw [hl]
      · exact hc.2.2 _ (by rw [hl]; rfl) _ (by simp)

/-! ## the cell invariant -/

/-- Semantic description of the state list `C` of the cell `(i,j)`. -/
def Cell (a b : List ℕ) (i j : ℕ) (C : List LState) : Prop :=
  (∀ s ∈ C, PathTo i j s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse)) ∧
  (∀ P, PathTo i j P → ∃ s ∈ C, s.1 = typical (pathSum a b P)) ∧
  (C.map Prod.fst).Nodup

def UpOk (a b : List ℕ) (i j : ℕ) (up : List LState) : Prop :=
  (i = 0 → up = []) ∧ ∀ i', i = i' + 1 → Cell a b i' j up

def LeftOk (a b : List ℕ) (i j : ℕ) (left : List LState) : Prop :=
  (j = 0 → left = []) ∧ ∀ j', j = j' + 1 → Cell a b i j' left

def DiagOk (a b : List ℕ) (i j : ℕ) (diag : List LState) : Prop :=
  (i = 0 ∧ j = 0 → diag = [([], [])]) ∧ ((i = 0 ∨ j = 0) → ¬ (i = 0 ∧ j = 0) → diag = []) ∧
    ∀ i' j', i = i' + 1 → j = j' + 1 → Cell a b i' j' diag

/-! ## `dedupKey` -/

theorem dedup_fold (l : List LState) :
    ∀ acc : List LState, (acc.map Prod.fst).Nodup →
      ((l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc).map
          Prod.fst).Nodup ∧
      (∀ s ∈ l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc,
          s ∈ acc ∨ s ∈ l) ∧
      (∀ s ∈ acc ++ l, ∃ s' ∈ l.foldl
          (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc, s'.1 = s.1) := by
  induction l with
  | nil =>
    intro acc h
    refine ⟨h, fun s hs => Or.inl hs, fun s hs => ⟨s, ?_, rfl⟩⟩
    simpa using hs
  | cons s l ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => decide (t.1 = s.1)) = true
    · rw [if_pos hany]
      obtain ⟨h1, h2, h3⟩ := ih acc hacc
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨t, ht, ht'⟩ := List.any_eq_true.1 hany
            obtain ⟨s', hs', e⟩ := h3 t (List.mem_append_left _ ht)
            exact ⟨s', hs', by rw [e]; simpa using ht'⟩
          · exact h3 x (List.mem_append_right _ hx)
    · rw [if_neg hany]
      have hnd : ((acc ++ [s]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hacc, by rw [List.map_singleton]; exact List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.map_singleton, List.mem_singleton] at hy
        subst hy
        intro hxy
        apply hany
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact List.any_eq_true.2 ⟨t, ht, by simpa using hxy⟩
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [s]) hnd
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp at h; simp [h])
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ (List.mem_append_left _ hx))
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h3 x (List.mem_append_left _ (List.mem_append_right _ (by simp)))
          · exact h3 x (List.mem_append_right _ hx)

theorem dedupKey_nodup (l : List LState) : ((dedupKey l).map Prod.fst).Nodup :=
  (dedup_fold l [] (by simp)).1

theorem dedupKey_sub {l : List LState} {s : LState} (h : s ∈ dedupKey l) : s ∈ l := by
  rcases (dedup_fold l [] (by simp)).2.1 s h with h | h
  · simp at h
  · exact h

theorem dedupKey_cover {l : List LState} {s : LState} (h : s ∈ l) : ∃ s' ∈ dedupKey l, s'.1 = s.1 :=
  (dedup_fold l [] (by simp)).2.2 s (by simpa using h)

/-! ## `typical` along paths -/

theorem typical_snoc (l : List ℕ) (z : ℕ) : typical (l ++ [z]) = push (typical l) z := by
  simp [typical, List.foldl_append]

theorem pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    pathSum a b (P ++ [(i, j)]) = pathSum a b P ++ [a.getD i 0 + b.getD j 0] := by
  simp [pathSum]

theorem typical_pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    typical (pathSum a b (P ++ [(i, j)])) = push (typical (pathSum a b P)) (a.getD i 0 + b.getD j 0) := by
  rw [pathSum_snoc, typical_snoc]

/-! ## one cell -/

theorem mem_cellOf {i j z : ℕ} {up left diag : List LState} {s : LState}
    (h : s ∈ cellOf i j z up left diag) :
    ∃ t ∈ up ++ left ++ diag, s = (push t.1 z, (i, j) :: t.2) := by
  unfold cellOf at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (dedupKey_sub h)
  exact ⟨t, ht, rfl⟩

theorem cell_step {a b : List ℕ} {i j : ℕ} {up left diag : List LState}
    (hup : UpOk a b i j up) (hleft : LeftOk a b i j left) (hdiag : DiagOk a b i j diag) :
    Cell a b i j (cellOf i j (a.getD i 0 + b.getD j 0) up left diag) := by
  set z := a.getD i 0 + b.getD j 0 with hz
  refine ⟨?_, ?_, dedupKey_nodup _⟩
  · -- soundness
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_cellOf hs
    have hrev : ((push t.1 z, (i, j) :: t.2) : LState).2.reverse = t.2.reverse ++ [(i, j)] := by simp
    have hty : ∀ P : List (ℕ × ℕ), t.1 = typical (pathSum a b P) → P = t.2.reverse →
        (push t.1 z, (i, j) :: t.2).1 = typical (pathSum a b (t.2.reverse ++ [(i, j)])) := by
      intro P hP hPe
      subst hPe
      simp only
      rw [typical_pathSum_snoc, ← hP]
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · -- up
        have hi : i ≠ 0 := by
          intro h0; rw [hup.1 h0] at ht; simp at ht
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        obtain ⟨hp, hs⟩ := (hup.2 i' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inl ⟨rfl, rfl⟩), hty _ hs rfl⟩
      · -- left
        have hj : j ≠ 0 := by
          intro h0; rw [hleft.1 h0] at ht; simp at ht
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        obtain ⟨hp, hs⟩ := (hleft.2 j' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inl ⟨rfl, rfl⟩)), hty _ hs rfl⟩
    · -- diag
      by_cases h00 : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h00
        rw [hdiag.1 ⟨rfl, rfl⟩] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        rw [hrev]
        refine ⟨by simpa using pathTo_zero, ?_⟩
        simp [typical, pathSum, push_nil, hz]
      · have hne : ¬ (i = 0 ∨ j = 0) := by
          intro h0; rw [hdiag.2.1 h0 h00] at ht; simp at ht
        push Not at hne
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.1
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.2
        obtain ⟨hp, hs⟩ := (hdiag.2.2 i' j' rfl rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inr ⟨rfl, rfl⟩)), hty _ hs rfl⟩
  · -- completeness
    intro P hP
    have hcover : ∀ (P' : List (ℕ × ℕ)) (t : LState), t ∈ up ++ left ++ diag →
        t.1 = typical (pathSum a b P') →
        ∃ s ∈ cellOf i j z up left diag, s.1 = typical (pathSum a b (P' ++ [(i, j)])) := by
      intro P' t ht htt
      have hmem : ((push t.1 z, (i, j) :: t.2) : LState) ∈
          (up ++ left ++ diag).map (fun s => (push s.1 z, (i, j) :: s.2)) := List.mem_map.2 ⟨t, ht, rfl⟩
      obtain ⟨s', hs', e⟩ := dedupKey_cover hmem
      refine ⟨s', hs', ?_⟩
      rw [e]
      simp only
      rw [typical_pathSum_snoc, ← htt]
    rcases hP.split with ⟨rfl, rfl, rfl⟩ | ⟨P', p, rfl, hp, hstep⟩
    · have hd := hdiag.1 ⟨rfl, rfl⟩
      have hmem : (([], []) : LState) ∈ up ++ left ++ diag := by rw [hd]; simp
      obtain ⟨s, hs, e⟩ := hcover [] _ hmem (by simp [typical, pathSum])
      exact ⟨s, hs, by simpa using e⟩
    · obtain ⟨p1, p2⟩ := p
      simp only at hp
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hup.2 p1 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_left _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hleft.2 p2 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_right _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hdiag.2.2 p1 p2 rfl rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_right _ hs) e

/-! ## rows -/

theorem tail_getD (ups : List (List LState)) (m : ℕ) : ups.tail.getD m [] = ups.getD (m + 1) [] := by
  cases ups <;> simp

theorem headD_eq (ups : List (List LState)) : ups.headD [] = ups.getD 0 [] := by
  cases ups <;> simp

theorem rowCells_ok (a b : List ℕ) (i : ℕ) : ∀ (bl : List ℕ) (j : ℕ) (ups : List (List LState))
    (diag left : List LState), bl = b.drop j →
    (∀ m, m < bl.length → UpOk a b i (j + m) (ups.getD m [])) → DiagOk a b i j diag → LeftOk a b i j left →
    (rowCells i (a.getD i 0) bl j ups diag left).length = bl.length ∧
    ∀ m, m < bl.length → Cell a b i (j + m) ((rowCells i (a.getD i 0) bl j ups diag left).getD m []) := by
  intro bl
  induction bl with
  | nil => intro j ups diag left _ _ _ _; simp [rowCells]
  | cons y rest ih =>
    intro j ups diag left hbl hup hdiag hleft
    have hj : b.getD j 0 = y := by
      have : (b.drop j)[0]? = some y := by rw [← hbl]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hrest : rest = b.drop (j + 1) := by
      have h1 : (b.drop j).drop 1 = rest := by rw [← hbl]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hc : Cell a b i j (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) := by
      have := cell_step (a := a) (b := b) (i := i) (j := j) (up := ups.headD []) (left := left) (diag := diag)
        (by rw [headD_eq]; simpa using hup 0 (by simp)) hleft hdiag
      rwa [hj] at this
    have hrec := ih (j + 1) ups.tail (ups.headD []) (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) hrest
      (by
        intro m hm
        rw [tail_getD]
        have := hup (m + 1) (by simpa using hm)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this)
      (by
        have h0 : UpOk a b i j (ups.getD 0 []) := by simpa using hup 0 (by simp)
        rw [headD_eq]
        refine ⟨by rintro ⟨_, h⟩; omega, fun h1 h2 => ?_, fun i' j' hi hj' => ?_⟩
        · rcases h1 with h1 | h1
          · exact h0.1 h1
          · omega
        · have := h0.2 i' hi
          have hjj : j = j' := by omega
          subst hjj; exact this)
      (by
        refine ⟨fun h => by omega, fun j' hj' => ?_⟩
        have : j' = j := by omega
        subst this; exact hc)
    simp only [rowCells]
    refine ⟨by rw [List.length_cons, List.length_cons, hrec.1], fun m hm => ?_⟩
    cases m with
    | zero => simpa using hc
    | succ m =>
      have := hrec.2 m (by simpa using hm)
      rw [show j + (m + 1) = j + 1 + m by omega]
      simpa using this

theorem latticeRows_ok (a b : List ℕ) : ∀ (al : List ℕ) (i : ℕ) (prev : List (List LState)),
    al = a.drop i → al ≠ [] → (∀ m, m < b.length → UpOk a b i m (prev.getD m [])) →
    (latticeRows b i al prev).length = b.length ∧
    ∀ m, m < b.length → Cell a b (a.length - 1) m ((latticeRows b i al prev).getD m []) := by
  intro al
  induction al with
  | nil => intro i prev _ h; exact absurd rfl h
  | cons x al' ih =>
    intro i prev hal _ hup
    have hi : i < a.length := by
      by_contra hcon
      rw [List.drop_of_length_le (by omega)] at hal
      exact absurd hal (by simp)
    have hx : a.getD i 0 = x := by
      have : (a.drop i)[0]? = some x := by rw [← hal]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hal' : al' = a.drop (i + 1) := by
      have h1 : (a.drop i).drop 1 = al' := by rw [← hal]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hrow := rowCells_ok a b i b 0 prev (if i = 0 then [([], [])] else []) [] (by simp)
      (by simpa using hup)
      ⟨fun h => by simp [h.1], fun h1 h2 => by
          rcases h1 with h1 | h1
          · exact absurd ⟨h1, rfl⟩ h2
          · have hne : i ≠ 0 := fun h => h2 ⟨h, rfl⟩
            simp [hne], fun i' j' _ h => by omega⟩
      ⟨fun _ => rfl, fun j' h => by omega⟩
    rw [hx] at hrow
    simp only [latticeRows]
    by_cases hnil : al' = []
    · subst hnil
      have : a.length = i + 1 := by
        have h1 : a.drop (i + 1) = [] := hal'.symm
        rw [List.drop_eq_nil_iff] at h1
        omega
      simp only [latticeRows]
      refine ⟨hrow.1, fun m hm => ?_⟩
      have e : a.length - 1 = i := by omega
      rw [e]
      simpa using hrow.2 m hm
    · exact ih (i + 1) _ hal' hnil (by
        intro m hm
        refine ⟨fun h => by omega, fun i' hi' => ?_⟩
        have : i' = i := by omega
        subst this
        simpa using hrow.2 m hm)

/-! ## the final cell -/

theorem latticeStates_cell {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    Cell a b (a.length - 1) (b.length - 1) (latticeStates a b) := by
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  have hrows := latticeRows_ok (x :: a') (y :: b') (x :: a') 0 [] (by simp) (by simp)
    (by intro m hm; exact ⟨fun _ => by simp, fun i' h => by omega⟩)
  have : latticeStates (x :: a') (y :: b') =
      (latticeRows (y :: b') 0 (x :: a') []).getD ((y :: b').length - 1) [] := by
    show (latticeRows (y :: b') 0 (x :: a') []).getLast?.getD [] = _
    rw [List.getLast?_eq_getElem?, hrows.1, List.getD_eq_getElem?_getD]
  rw [this]
  exact hrows.2 _ (by simp)

@[simp] theorem latticeStates_nil_left (b : List ℕ) : latticeStates [] b = [] := by
  simp [latticeStates]

@[simp] theorem latticeStates_nil_right (a : List ℕ) : latticeStates a [] = [] := by
  cases a <;> simp [latticeStates]

/-- **NEW** soundness of `latticeStates`: every state is `τ` of the sums along its recorded path (reversed). -/
theorem latticeStates_sound {a b : List ℕ} {s : LState} (h : s ∈ latticeStates a b) :
    IsLatticePath a b s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse) := by
  have ha : a ≠ [] := by rintro rfl; simp at h
  have hb : b ≠ [] := by rintro rfl; simp at h
  exact (latticeStates_cell ha hb).1 s h

/-- **NEW** completeness of `latticeStates`: the `τ` of the sums along every lattice path is a state. -/
theorem latticeStates_complete {a b : List ℕ} {P : List (ℕ × ℕ)} (hP : IsLatticePath a b P) (ha : a ≠ [])
    (hb : b ≠ []) : ∃ s ∈ latticeStates a b, s.1 = typical (pathSum a b P) :=
  (latticeStates_cell ha hb).2.1 P hP

/-! ## `findPath` -/

/-- **NEW** `findPath` returns a lattice path whose `τ`-sum (minus `|S|`) is dominated by `want`. -/
theorem findPath_spec {sa sb : List ℕ} {c : ℕ} {want : List ℕ} {Q : List (ℕ × ℕ)}
    (h : findPath sa sb c want = some Q) :
    IsLatticePath sa sb Q ∧ Dom ((typical (pathSum sa sb Q)).map (· - c)) want := by
  unfold findPath at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some hs
  have hpred := List.find?_some hs
  obtain ⟨hpath, hty⟩ := latticeStates_sound hmem
  refine ⟨hpath, ?_⟩
  rw [← hty]
  exact dom_iff_domB.2 hpred

/-- **NEW** `findPath` succeeds when some lattice path has a dominated `τ`-sum. -/
theorem findPath_complete {sa sb : List ℕ} {c : ℕ} {want : List ℕ} {Q : List (ℕ × ℕ)}
    (hQ : IsLatticePath sa sb Q) (hd : Dom ((typical (pathSum sa sb Q)).map (· - c)) want) (ha : sa ≠ [])
    (hb : sb ≠ []) : ∃ Q', findPath sa sb c want = some Q' := by
  obtain ⟨s, hs, e⟩ := latticeStates_complete hQ ha hb
  have hp : (fun s : LState => domB (s.1.map (· - c)) want) s = true := by
    show domB (s.1.map (· - c)) want = true
    rw [e]; exact dom_iff_domB.1 hd
  have hsome : ((latticeStates sa sb).find? (fun s => domB (s.1.map (· - c)) want)).isSome = true :=
    List.find?_isSome.2 ⟨s, hs, hp⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨t.2.reverse, by unfold findPath; rw [ht]; rfl⟩

/-! ## lattice paths versus `pathSums` -/

theorem chain_le_last : ∀ (P : List (ℕ × ℕ)) (p : ℕ × ℕ), (p :: P).IsChain LStep →
    ∀ x ∈ (p :: P).getLast?, p.1 ≤ x.1 ∧ p.2 ≤ x.2 := by
  intro P
  induction P with
  | nil => intro p _ x hx; simp at hx; subst hx; exact ⟨le_rfl, le_rfl⟩
  | cons q P ih =>
    intro p hc x hx
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hx
    obtain ⟨h1, h2⟩ := ih q hc.2 x hx
    rcases hc.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

theorem mem_pathSums_of_path (a b : List ℕ) : ∀ (P : List (ℕ × ℕ)) (i j : ℕ),
    P.head? = some (i, j) → P.getLast? = some (a.length - 1, b.length - 1) → P.IsChain LStep →
    i < a.length → j < b.length → pathSum a b P ∈ pathSums (a.drop i) (b.drop j) := by
  intro P
  induction P with
  | nil => intro i j h; simp at h
  | cons p P ih =>
    intro i j h1 h2 h3 hi hj
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons]
    cases P with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h2
      left
      refine ⟨List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), ?_⟩
      simp [pathSum, hgx', hgy']
    | cons q P' =>
      rw [List.isChain_cons_cons] at h3
      rw [List.getLast?_cons_cons] at h2
      have hlast := chain_le_last P' q h3.2 _ (by rw [h2]; rfl)
      simp only at hlast
      have hq1 : q.1 < a.length := by omega
      have hq2 : q.2 < b.length := by omega
      have hIH := ih q.1 q.2 (by simp) h2 h3.2 hq1 hq2
      right
      have hps : pathSum a b ((i, j) :: q :: P') = (a[i] + b[j]) :: pathSum a b (q :: P') := by
        simp [pathSum, hgx', hgy']
      refine ⟨pathSum a b (q :: P'), ?_, hps⟩
      rcases h3.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hj] at hIH
        exact Or.inl hIH
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hi] at hIH
        exact Or.inr (Or.inl hIH)
      · simp only at e1 e2
        rw [e1, e2] at hIH
        exact Or.inr (Or.inr hIH)

theorem path_of_mem_pathSums (a b : List ℕ) : ∀ (n i j : ℕ) (c : List ℕ),
    (a.length - i) + (b.length - j) = n → i < a.length → j < b.length →
    c ∈ pathSums (a.drop i) (b.drop j) →
    ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
      P.IsChain LStep ∧ c = pathSum a b P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j c hn hi hj hc
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons] at hc
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩
    · have h1' := List.drop_eq_nil_iff.1 h1
      have h2' := List.drop_eq_nil_iff.1 h2
      refine ⟨[(i, j)], rfl, ?_, List.isChain_singleton _, ?_⟩
      · simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq]; omega
      · simp [pathSum, hgx', hgy']
    · have hnext : ∀ i' j', i < a.length → j < b.length → (i' = i + 1 ∨ i' = i) → (j' = j + 1 ∨ j' = j) →
          (i' ≠ i ∨ j' ≠ j) → p ∈ pathSums (a.drop i') (b.drop j') →
          ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
            P.IsChain LStep ∧ (a[i] + b[j]) :: p = pathSum a b P := by
        intro i' j' _ _ hi' hj' hne hpm
        have hi2 : i' < a.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := a) (i := i') (by omega)] at hpm
          simp at hpm
        have hj2 : j' < b.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := b) (i := j') (by omega)] at hpm
          simp at hpm
        obtain ⟨P', hh, hl, hch, rfl⟩ := ih ((a.length - i') + (b.length - j')) (by omega) i' j' p rfl hi2 hj2 hpm
        cases P' with
        | nil => simp at hh
        | cons q Q =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          refine ⟨(i, j) :: (i', j') :: Q, rfl, ?_, ?_, ?_⟩
          · rw [List.getLast?_cons_cons]; exact hl
          · rw [List.isChain_cons_cons]
            refine ⟨?_, hch⟩
            unfold LStep
            simp only
            omega
          · simp [pathSum, hgx', hgy']
      rcases hp with hp | hp | hp
      · rw [← List.drop_eq_getElem_cons hj] at hp
        exact hnext (i + 1) j hi hj (Or.inl rfl) (Or.inr rfl) (Or.inl (by omega)) hp
      · rw [← List.drop_eq_getElem_cons hi] at hp
        exact hnext i (j + 1) hi hj (Or.inr rfl) (Or.inl rfl) (Or.inr (by omega)) hp
      · exact hnext (i + 1) (j + 1) hi hj (Or.inl rfl) (Or.inl rfl) (Or.inl (by omega)) hp

theorem mem_pathSums_iff {a b c : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    c ∈ pathSums a b ↔ ∃ P, IsLatticePath a b P ∧ c = pathSum a b P := by
  have hi : 0 < a.length := List.length_pos_iff.2 ha
  have hj : 0 < b.length := List.length_pos_iff.2 hb
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3, h4⟩ := path_of_mem_pathSums a b _ 0 0 c rfl hi hj (by simpa using h)
    exact ⟨P, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨P, ⟨h1, h2, h3⟩, rfl⟩
    simpa using mem_pathSums_of_path a b P 0 0 h1 h2 h3 hi hj

/-- (BP3 `mem_ringTypList`) the lattice DP computes `ringTyp`. -/
theorem mem_ringTypList {a b d : List ℕ} : d ∈ ringTypList a b ↔ d ∈ ringTyp a b := by
  by_cases ha : a = []
  · subst ha; simp [ringTypList, ringTyp]
  by_cases hb : b = []
  · subst hb; simp [ringTypList, ringTyp]
  unfold ringTypList ringTyp
  simp only [List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hpath, hty⟩ := latticeStates_sound hs
    exact ⟨pathSum a b s.2.reverse, (mem_pathSums_iff ha hb).2 ⟨_, hpath, rfl⟩, hty.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (mem_pathSums_iff ha hb).1 hc
    obtain ⟨s, hs, e⟩ := latticeStates_complete hP ha hb
    exact ⟨s, hs, e⟩

end Lax689794Proofs.Chars

end SourceModule16

-- Lax689794Proofs.Chars.JoinSeq
section SourceModule17

/-!
# Sequence-level content of the join (C3)

* `Ext.map`, `Dom.map_mono`, `Dom.exists_le`: small extra API on `Ext`/`Dom`;
* `join_seq`: the exact sum of two exact sequences (minus the label size) is dominated by an element of the run
  sequences produced by `joinC`, i.e. Lemma 3.14 in the form used by `char_join_dom`.
-/

namespace Lax689794Proofs.Seq

/-! ## `Ext`, `Dom` and monotone maps -/

theorem Ext.map' (g : ℕ → ℕ) : ∀ {a w : List ℕ}, Ext a w → Ext (a.map g) (w.map g) := by
  intro a
  induction a with
  | nil => intro w h; rw [ext_nil_iff] at h; subst h; exact ext_nil_nil
  | cons x a ih =>
    intro w h
    obtain ⟨p, u, rfl, hu⟩ := ext_cons_iff.1 h
    refine ext_cons_iff.2 ⟨p, u.map g, ?_, ih hu⟩
    simp [List.map_replicate]

theorem LeSeq.map_mono {g : ℕ → ℕ} (hg : ∀ x y, x ≤ y → g x ≤ g y) {a b : List ℕ} (h : LeSeq a b) :
    LeSeq (a.map g) (b.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hg _ _ hab) ih

theorem Dom.map_mono {g : ℕ → ℕ} (hg : ∀ x y, x ≤ y → g x ≤ g y) {a b : List ℕ} (h : Dom a b) :
    Dom (a.map g) (b.map g) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  exact ⟨a'.map g, b'.map g, ha.map' g, hb.map' g, hle.map_mono hg⟩

theorem LeSeq.exists_le {a b : List ℕ} (h : LeSeq a b) : ∀ x ∈ a, ∃ y ∈ b, x ≤ y := by
  induction h with
  | nil => intro x hx; simp at hx
  | @cons p q as bs hpq _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨q, List.mem_cons_self, hpq⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem Dom.exists_le {a b : List ℕ} (h : Dom a b) {x : ℕ} (hx : x ∈ a) : ∃ y ∈ b, x ≤ y := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  obtain ⟨y, hy, hxy⟩ := hle.exists_le x ((ha.mem).2 hx)
  exact ⟨y, (hb.mem).1 hy, hxy⟩

theorem zadd_mem {e1 e2 : List ℕ} (hl : e1.length = e2.length) {w : ℕ} (hw : w ∈ zadd e1 e2) :
    ∃ x ∈ e1, ∃ y ∈ e2, w = x + y := by
  induction e1 generalizing e2 with
  | nil => simp [zadd] at hw
  | cons a e1 ih =>
    cases e2 with
    | nil => simp at hl
    | cons b e2 =>
      simp only [zadd, List.zipWith_cons_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := ih (by simpa using hl) hw
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

theorem Dom.ne_nil_left {a b : List ℕ} (h : Dom a b) (hb : b ≠ []) : a ≠ [] := by
  rintro rfl
  obtain ⟨a', b', ha, hb', hle⟩ := h
  rw [ext_nil_iff] at ha
  subst ha
  have : b' = [] := List.length_eq_zero_iff.1 (by simpa using (LeSeq.length_eq hle).symm)
  subst this
  exact hb (ext_nil_right.1 hb')

end Lax689794Proofs.Seq

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq CT

/-! ## the join of two exact sequences -/

/-- Lemma 3.14 in the form used by the join: `e3 = e1 + e2 - s` is dominated by (the `s`-shift of) a typical ring sum
of `τ e1, τ e2`, and that shift is one of the run sequences that `joinC` produces. -/
theorem join_seq {e1 e2 : List ℕ} {s kmax : ℕ} (hl : e1.length = e2.length) (hne : e1 ≠ [])
    (h1 : ∀ x ∈ e1, s ≤ x) (hkm : ∀ x ∈ (zadd e1 e2).map (· - s), x ≤ kmax) :
    ∃ d ∈ (((ringTypList (typical e1) (typical e2)).map (fun d => d.map (· - s))).dedup.filter
        (fun d => d.all (· ≤ kmax))), Dom d (typical ((zadd e1 e2).map (· - s))) := by
  have hR : RingSum e1 e2 (zadd e1 e2) := RingSum.mk (Ext.refl _) (Ext.refl _) hl
  obtain ⟨c', hc', hdom⟩ := RingSum.dom_typical hR
  have hd0 : typical c' ∈ ringTyp (typical e1) (typical e2) :=
    (mem_ringTyp (typical_ne_nil hne)).2 ⟨c', hc', rfl⟩
  have hdom' : Dom (typical c') (typical (zadd e1 e2)) := dom_typical_iff.1 hdom
  have hge : ∀ x ∈ zadd e1 e2, s ≤ x := by
    intro x hx
    obtain ⟨p, hp, q, _, rfl⟩ := zadd_mem hl hx
    have := h1 p hp; omega
  refine ⟨(typical c').map (· - s), ?_, ?_⟩
  · rw [List.mem_filter, List.mem_dedup, List.mem_map]
    refine ⟨⟨typical c', mem_ringTypList.2 hd0, rfl⟩, ?_⟩
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w, hw, hzw⟩ := hdom'.exists_le hz
    have hw' := mem_of_mem_typical hw
    have := hkm (w - s) (List.mem_map.2 ⟨w, hw', rfl⟩)
    simpa using (by omega : z - s ≤ kmax)
  · rw [typical_map_sub _ s hge]
    exact hdom'.map_mono (fun x y h => Nat.sub_le_sub_right h s)

end Lax689794Proofs.Chars

end SourceModule17

-- Lax689794Proofs.Trees.NiceLemmas
section SourceModule18

/-!
# Basic facts about nice trees (T2)

The recursive predicates `RT.Conn`, `RT.Width`, `RT.IsTD` unfolded on `NT.toRT`, so that everything can be proved by
induction on `NT` (a plain inductive type).
-/

namespace Lax689794Proofs.Trees

namespace NT

@[simp] lemma bag_leaf : bag leaf = ∅ := rfl

@[simp] lemma bag_intro (v : ℕ) (c : NT) : bag (intro v c) = insert v (bag c) := rfl

@[simp] lemma bag_forget (v : ℕ) (c : NT) : bag (forget v c) = (bag c).erase v := rfl

@[simp] lemma bag_join (a b : NT) : bag (join a b) = bag a := rfl

/-- All vertices occurring in the tree. -/
abbrev vs (t : NT) : Finset ℕ := t.toRT.verts

/-- The bags of all nodes (root first). -/
abbrev bs (t : NT) : List (Finset ℕ) := t.toRT.bags

@[simp] lemma vs_leaf : vs leaf = ∅ := by simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_intro (v : ℕ) (c : NT) : vs (intro v c) = bag (intro v c) ∪ vs c := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_forget (v : ℕ) (c : NT) : vs (forget v c) = bag (forget v c) ∪ vs c := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_join (a b : NT) : vs (join a b) = bag a ∪ (vs a ∪ vs b) := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma bs_leaf : bs leaf = [∅] := by simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_intro (v : ℕ) (c : NT) : bs (intro v c) = bag (intro v c) :: bs c := by
  simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_forget (v : ℕ) (c : NT) : bs (forget v c) = bag (forget v c) :: bs c := by
  simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_join (a b : NT) : bs (join a b) = bag a :: (bs a ++ bs b) := by
  simp [bs, toRT, RT.bags, RT.bagsL]

/-- The root bag is the first bag. -/
lemma bag_mem_bs (t : NT) : t.bag ∈ bs t := by
  cases t <;> simp

/-- The root bag is among the vertices. -/
lemma bag_subset_vs (t : NT) : t.bag ⊆ vs t := by
  cases t <;> simp

/-- Membership in `vs` as membership in some bag. -/
lemma mem_vs_iff (t : NT) (u : ℕ) : u ∈ vs t ↔ ∃ X ∈ bs t, u ∈ X := by
  induction t with
  | leaf => simp
  | intro v c ih => simp [ih, or_assoc]
  | forget v c ih => simp [ih]
  | join a b ih₁ ih₂ =>
    simp only [vs_join, bs_join, Finset.mem_union, List.mem_cons, List.mem_append, ih₁, ih₂]
    constructor
    · rintro (h | ⟨X, hX, hu⟩ | ⟨X, hX, hu⟩)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨X, Or.inr (Or.inl hX), hu⟩
      · exact ⟨X, Or.inr (Or.inr hX), hu⟩
    · rintro ⟨X, (rfl | hX | hX), hu⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl ⟨X, hX, hu⟩)
      · exact Or.inr (Or.inr ⟨X, hX, hu⟩)

lemma vs_subset_of_mem_bs {t : NT} {X : Finset ℕ} (h : X ∈ bs t) : X ⊆ vs t := by
  intro u hu; exact (mem_vs_iff t u).2 ⟨X, h, hu⟩

/-- `RT.Conn` of a nice tree, unfolded. -/
def NConn : NT → Prop
  | leaf => True
  | intro v c => v ∉ vs c ∧ NConn c
  | forget _ c => NConn c
  | join a b => (∀ u, u ∈ vs a → u ∈ vs b → u ∈ bag a) ∧ NConn a ∧ NConn b

@[simp] lemma rootBag_toRT (t : NT) : t.toRT.rootBag = t.bag := by
  cases t <;> rfl

lemma conn_toRT_iff {t : NT} (h : t.Wf) : t.toRT.Conn ↔ NConn t := by
  induction t with
  | leaf => simp [toRT, RT.Conn, RT.ConnL, NConn]
  | intro v c ih =>
    obtain ⟨hv, hc⟩ := h
    have := ih hc
    simp only [toRT, RT.Conn, RT.ConnL, NConn, this, List.mem_singleton, forall_eq, rootBag_toRT,
      List.pairwise_singleton, and_true]
    constructor
    · rintro ⟨hn, hall⟩
      refine ⟨fun hvc => hv (hall v (by simp) hvc), hn⟩
    · rintro ⟨hvc, hn⟩
      refine ⟨hn, fun u hu hu' => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd hu' hvc
      · exact hu
  | forget v c ih =>
    have := ih h.2
    simp only [toRT, RT.Conn, RT.ConnL, NConn, this, List.mem_singleton, forall_eq, rootBag_toRT,
      List.pairwise_singleton, and_true]
    constructor
    · exact fun h => h.1
    · exact fun hn => ⟨hn, fun u hu _ => Finset.mem_of_mem_erase hu⟩
  | join a b ih₁ ih₂ =>
    obtain ⟨hab, ha, hb⟩ := h
    have h1 := ih₁ ha
    have h2 := ih₂ hb
    simp [toRT, RT.Conn, RT.ConnL, NConn, h1, h2, hab]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, hj⟩
      exact ⟨hj, h1, h2⟩
    · rintro ⟨hj, h1, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨fun _ hv _ => hv, fun _ hv _ => hv⟩, hj⟩

end NT

end Lax689794Proofs.Trees

end SourceModule18

-- Lax689794Proofs.Chars.Restrict
section SourceModule19

/-!
# Graph-level basics of the exact layer (C2/C3 part 1)

* `good_of_isNiceTD`: a nice tree decomposition of `G[U]` satisfies the side conditions `NT.Good`;
* `PTD.restrict_intro`, `PTD.restrict_join_left`, `PTD.restrict_join_right`: restricting a partial decomposition
  of a node to the vertices below a child gives a partial decomposition of the child.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## `NT.under` versus the vertices of the tree -/

theorem NT.under_subset_vs : ∀ t : NT, t.under ⊆ t.vs := by
  intro t
  induction t with
  | leaf => simp [NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.under, Finset.mem_insert] at hx
    rw [NT.vs_intro]
    rcases hx with rfl | hx
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (ih hx)
  | forget v c ih =>
    intro x hx
    rw [NT.vs_forget]
    exact Finset.mem_union_right _ (ih hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.under, Finset.mem_union] at hx
    rw [NT.vs_join]
    rcases hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (iha hx))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (ihb hx))

/-! ## a child of a tree decomposition is a tree decomposition -/

theorem RT.IsTD.kid {G : SimpleGraph ℕ} {U : Finset ℕ} {b : Finset ℕ} {ks : List RT}
    (h : (RT.node b ks).IsTD G U) {k : RT} (hk : k ∈ ks) : k.IsTD G k.verts := by
  obtain ⟨hks, h2, h3⟩ := (RT.conn_node_iff b ks).1 h.conn
  refine ⟨rfl, ?_, hks k hk⟩
  intro u v huv hu hv
  have hUu : u ∈ U := by
    rw [← h.verts_eq, RT.verts_node]; exact Or.inr ⟨k, hk, hu⟩
  have hUv : v ∈ U := by
    rw [← h.verts_eq, RT.verts_node]; exact Or.inr ⟨k, hk, hv⟩
  obtain ⟨X, hX, hxu, hxv⟩ := h.edges u v huv hUu hUv
  rcases (RT.bags_node b ks).1 hX with rfl | ⟨k', hk', hX'⟩
  · exact ⟨k.rootBag, RT.root_mem_bags k, h2 k hk u hxu hu, h2 k hk v hxv hv⟩
  · by_cases hkk : k' = k
    · subst hkk; exact ⟨X, hX', hxu, hxv⟩
    · have hu' : u ∈ k'.verts := (RT.mem_verts_iff k' u).2 ⟨X, hX', hxu⟩
      have hv' : v ∈ k'.verts := (RT.mem_verts_iff k' v).2 ⟨X, hX', hxv⟩
      have hpw := List.pairwise_iff_get.1 h3
      obtain ⟨i, rfl⟩ := List.get_of_mem hk
      obtain ⟨j, rfl⟩ := List.get_of_mem hk'
      have hne : i ≠ j := fun e => hkk (by rw [e])
      have key : ∀ x, x ∈ (ks.get j).verts → x ∈ (ks.get i).verts → x ∈ b := by
        intro x hxj hxi
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hpw i j hlt x hxi hxj
        · exact hpw j i hlt x hxj hxi
      exact ⟨(ks.get i).rootBag, RT.root_mem_bags _, h2 _ (List.get_mem _ _) u (key u hu' hu) hu,
        h2 _ (List.get_mem _ _) v (key v hv' hv) hv⟩

/-! ## `good_of_isNiceTD` -/

theorem good_of_isTD {adj : Adj} : ∀ {t : NT} {U : Finset ℕ}, t.Wf → t.toRT.IsTD adj.graph U → t.Good adj := by
  intro t
  induction t with
  | leaf => intro U _ _; trivial
  | intro v c ih =>
    intro U hw h
    obtain ⟨hv, hwc⟩ := hw
    have hkid : c.toRT.IsTD adj.graph c.toRT.verts := by
      have h' : (RT.node (NT.bag (NT.intro v c)) [c.toRT]).IsTD adj.graph U := h
      exact RT.IsTD.kid h' (List.mem_singleton_self _)
    have hgood := ih hwc hkid
    have hconn := (NT.conn_toRT_iff (t := NT.intro v c) ⟨hv, hwc⟩).1 h.conn
    have hvs : v ∉ c.vs := hconn.1
    refine ⟨hv, ?_, fun hu => hvs (NT.under_subset_vs c hu), hgood⟩
    intro u hu hadj
    have huvs : u ∈ c.vs := NT.under_subset_vs c hu
    have hne : v ≠ u := fun e => hvs (e ▸ huvs)
    have hadjG : adj.graph.Adj v u := by
      simp only [Adj.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl hadj⟩
    have hvU : v ∈ U := by
      rw [← h.verts_eq]; simp [NT.toRT, RT.verts_node]
    have huU : u ∈ U := by
      rw [← h.verts_eq]
      simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨c.toRT, List.mem_singleton_self _, huvs⟩
    obtain ⟨X, hX, hxv, hxu⟩ := h.edges v u hadjG hvU huU
    have hX' : X ∈ (RT.node (NT.bag (NT.intro v c)) [c.toRT]).bags := hX
    rcases (RT.bags_node _ _).1 hX' with rfl | ⟨k, hk, hXk⟩
    · rcases Finset.mem_insert.1 hxu with rfl | hu'
      · exact absurd rfl hne
      · exact hu'
    · rw [List.mem_singleton] at hk; subst hk
      exact absurd ((NT.mem_vs_iff c v).2 ⟨X, hXk, hxv⟩) hvs
  | forget v c ih =>
    intro U hw h
    obtain ⟨hv, hwc⟩ := hw
    have hkid : c.toRT.IsTD adj.graph c.toRT.verts := by
      have h' : (RT.node (NT.bag (NT.forget v c)) [c.toRT]).IsTD adj.graph U := h
      exact RT.IsTD.kid h' (List.mem_singleton_self _)
    exact ⟨hv, ih hwc hkid⟩
  | join a b iha ihb =>
    intro U hw h
    obtain ⟨hab, hwa, hwb⟩ := hw
    have h' : (RT.node (NT.bag a) [a.toRT, b.toRT]).IsTD adj.graph U := h
    have hka : a.toRT.IsTD adj.graph a.toRT.verts := RT.IsTD.kid h' (by simp)
    have hkb : b.toRT.IsTD adj.graph b.toRT.verts := RT.IsTD.kid h' (by simp)
    have hconn := (NT.conn_toRT_iff (t := NT.join a b) ⟨hab, hwa, hwb⟩).1 h.conn
    refine ⟨hab, ?_, iha hwa hka, ihb hwb hkb, ?_⟩
    · intro u hu
      exact hconn.1 u (NT.under_subset_vs a (Finset.mem_inter.1 hu).1) (NT.under_subset_vs b (Finset.mem_inter.1 hu).2)
    · -- no edge between the two sides outside the bag
      intro u hu v hv hadj
      by_cases huv : u = v
      · subst huv
        exact Or.inl (hconn.1 u (NT.under_subset_vs a hu) (NT.under_subset_vs b hv))
      · have hadjG : adj.graph.Adj u v := by
          simp only [Adj.graph, SimpleGraph.fromRel_adj]; exact ⟨huv, hadj⟩
        have hua : u ∈ a.vs := NT.under_subset_vs a hu
        have hvb : v ∈ b.vs := NT.under_subset_vs b hv
        have huU : u ∈ U := by
          rw [← h.verts_eq]
          simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨a.toRT, by simp, hua⟩
        have hvU : v ∈ U := by
          rw [← h.verts_eq]
          simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨b.toRT, by simp, hvb⟩
        obtain ⟨X, hX, hxu, hxv⟩ := h.edges u v hadjG huU hvU
        have hX' : X ∈ (RT.node (NT.bag a) [a.toRT, b.toRT]).bags := hX
        rcases (RT.bags_node _ _).1 hX' with rfl | ⟨k, hk, hXk⟩
        · exact Or.inl hxu
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact Or.inr (hconn.1 v ((NT.mem_vs_iff _ v).2 ⟨X, hXk, hxv⟩) hvb)
          · rw [List.mem_singleton] at hk; subst hk
            exact Or.inl (hconn.1 u hua ((NT.mem_vs_iff _ u).2 ⟨X, hXk, hxu⟩))

theorem good_of_isNiceTD {adj : Adj} {U : Finset ℕ} {t : NT} {w : ℕ}
    (h : t.IsNiceTD adj.graph U w) : t.Good adj :=
  good_of_isTD h.1 h.2.1

/-! ## restrictions of partial decompositions -/

end Lax689794Proofs.Chars

end SourceModule19

-- Lax689794Proofs.Chars.Dom
section SourceModule20

/-!
# `DomC` is a preorder, and `domCB` decides it (work package C1)

`DomC a b` ("`a` is at least as good as `b`") = same shape, same labels, run-wise `Seq.Dom`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

mutual
theorem DomC.refl : ∀ c : CT, DomC c c
  | node S y ks => ⟨rfl, Dom.refl y, DomCL.refl ks⟩
theorem DomCL.refl : ∀ l : List CT, DomCL l l
  | [] => trivial
  | k :: ks => ⟨DomC.refl k, DomCL.refl ks⟩
end

mutual
theorem DomC.trans_rec : ∀ {a b c : CT}, DomC a b → DomC b c → DomC a c
  | node S y ks, node S' y' ks', node S'' y'' ks'', h1, h2 =>
    ⟨h1.1.trans h2.1, Dom.trans h1.2.1 h2.2.1, DomCL.trans_rec h1.2.2 h2.2.2⟩
theorem DomCL.trans_rec : ∀ {a b c : List CT}, DomCL a b → DomCL b c → DomCL a c
  | [], [], [], _, _ => trivial
  | k :: ks, k' :: ks', k'' :: ks'', h1, h2 => ⟨DomC.trans_rec h1.1 h2.1, DomCL.trans_rec h1.2 h2.2⟩
end

theorem DomC.trans_pair : (type_of% @DomC.trans_rec) ∧ (type_of% @DomCL.trans_rec) :=
  ⟨@DomC.trans_rec, @DomCL.trans_rec⟩

theorem DomC.trans : type_of% @DomC.trans_rec := DomC.trans_pair.1

mutual
theorem domCB_iff_aux_rec : ∀ (a b : CT), domCB a b = true ↔ DomC a b
  | node S y ks, node S' y' ks' => by
    simp only [domCB, DomC, Bool.and_eq_true, decide_eq_true_eq, ← dom_iff_domB, and_assoc]
    rw [domCBL_iff_aux_rec ks ks']
theorem domCBL_iff_aux_rec : ∀ (a b : List CT), domCBL a b = true ↔ DomCL a b
  | [], [] => by simp [domCBL, DomCL]
  | [], _ :: _ => by simp [domCBL, DomCL]
  | _ :: _, [] => by simp [domCBL, DomCL]
  | k :: ks, k' :: ks' => by
    simp only [domCBL, DomCL, Bool.and_eq_true]
    rw [domCB_iff_aux_rec k k', domCBL_iff_aux_rec ks ks']
end

theorem domCB_iff_pair : (type_of% @domCB_iff_aux_rec) ∧ (type_of% @domCBL_iff_aux_rec) :=
  ⟨@domCB_iff_aux_rec, @domCBL_iff_aux_rec⟩

theorem domCB_iff {a b : CT} : domCB a b = true ↔ DomC a b := domCB_iff_pair.1 a b

end CT

end Lax689794Proofs.Chars

end SourceModule20

-- Lax689794Proofs.Chars.Join
section SourceModule21

/-!
# The exact join layer (C3): `char_join_dom` (Lemma 3.14) and `joinC_mono` (Lemma 3.13 per run)

* `AR.All P` — a predicate on the chains of every run of an analysis (a generic invariant carrier);
* `analyze_all` — chains are non-empty, every chain node of a run with label `S` has `bag ∩ B = S` and is a bag of
  the analysed tree;
* `joinC_charF` — for one analysis `r` and three size functions with `f₃ + |S| = f₁ + f₂` on the chains, the join of
  `charF f₁` and `charF f₂` contains an element dominating `charF f₃`;
* `char_join_dom`, `joinC_mono`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## invariants on analyses -/

mutual
/-- `P` holds of (label, chain) of every run. -/
def AR.All (P : Finset ℕ → List CNode → Prop) : AR → Prop
  | .run S c ks => P S c ∧ AR.AllL P ks
def AR.AllL (P : Finset ℕ → List CNode → Prop) : List AR → Prop
  | [] => True
  | k :: ks => AR.All P k ∧ AR.AllL P ks
end

theorem AR.allL_iff (P : Finset ℕ → List CNode → Prop) : ∀ ks : List AR, AR.AllL P ks ↔ ∀ k ∈ ks, AR.All P k
  | [] => by simp [AR.AllL]
  | k :: ks => by simp [AR.AllL, AR.allL_iff P ks]

theorem AR.all_run (P : Finset ℕ → List CNode → Prop) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.All P (.run S c ks) ↔ P S c ∧ ∀ k ∈ ks, AR.All P k := by
  simp [AR.All, AR.allL_iff]

theorem AR.All.mono {P Q : Finset ℕ → List CNode → Prop} (h : ∀ S c, P S c → Q S c) :
    ∀ r : AR, AR.All P r → AR.All Q r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.all_run, AR.all_run]
    rintro ⟨h1, h2⟩
    exact ⟨h S c h1, fun k hk => ih k hk (h2 k hk)⟩

theorem AR.All.kid {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) {k : AR} (hk : k ∈ r.kids) :
    AR.All P k := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).2 k hk

theorem AR.All.here {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) : P r.S r.chain := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).1

theorem mkNode_all (P : Finset ℕ → List CNode → Prop) (S X : Finset ℕ) (junk : List RT) (core : List AR)
    (hcore : ∀ r ∈ core, AR.All P r) (hroot : P S [⟨X, junk⟩])
    (hmerge : ∀ k ∈ core, k.S = S → P k.S k.chain → P S (⟨X, junk⟩ :: k.chain)) : AR.All P (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, AR.all_run]
    exact ⟨hroot, by simp⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      have := hmerge (.run S' c ks) (by simp) rfl hk.here
      simp only [AR.S, AR.chain, AR.kids, if_true, AR.all_run] at this ⊢
      exact ⟨this, fun k' hk' => hk.kid hk'⟩
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, AR.all_run]
      exact ⟨hroot, by simpa using hk⟩
  · simp only [mkNode, AR.all_run]
    refine ⟨hroot, fun r hr => ?_⟩
    have hr' : r ∈ k :: k2 :: t := by
      unfold sortAR at hr
      exact (List.mergeSort_perm _ _).mem_iff.1 hr
    exact hcore r hr'

theorem analyze_all (B : Finset ℕ) : ∀ t : RT,
    AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ t.bags) (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    have hcore : ∀ r ∈ ((ks.map (fun k => (k, analyze B k))).filter
        (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd,
        AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ (RT.node X ks).bags) r := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      refine AR.All.mono ?_ _ (ih k hk)
      intro S c ⟨hne, hn⟩
      refine ⟨hne, fun n hn' => ⟨(hn n hn').1, ?_⟩⟩
      exact (RT.bags_node X ks).2 (Or.inr ⟨k, hk, (hn n hn').2⟩)
    apply mkNode_all _ _ _ _ _ hcore
    · refine ⟨by simp, fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
    · intro k hk hkS ⟨hne, hn⟩
      refine ⟨by simp, fun n hn' => ?_⟩
      rcases List.mem_cons.1 hn' with rfl | hn'
      · exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
      · obtain ⟨h1, h2⟩ := (hcore k hk).here
        obtain ⟨h1', h2'⟩ := h2 n hn'
        exact ⟨by rw [h1', hkS], h2'⟩

/-! ## the join of one analysis -/

theorem zadd_map {α : Type} (l : List α) (g1 g2 : α → ℕ) :
    zadd (l.map g1) (l.map g2) = l.map (fun x => g1 x + g2 x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [zadd] at ih ⊢

theorem joinKids_charF (kmax : ℕ) (f1 f2 f3 : Finset ℕ → ℕ) : ∀ ks : List AR,
    (∀ k ∈ ks, ∃ c ∈ joinC kmax (AR.charF f1 k) (AR.charF f2 k), DomC c (AR.charF f3 k)) →
    ∃ kk ∈ joinKids kmax (ks.map (AR.charF f1)) (ks.map (AR.charF f2)), DomCL kk (ks.map (AR.charF f3)) := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨[], by simp [joinKids], trivial⟩
  | cons k ks ih =>
    intro h
    obtain ⟨c, hc, hdc⟩ := h k (by simp)
    obtain ⟨kk, hkk, hdk⟩ := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    refine ⟨c :: kk, ?_, hdc, hdk⟩
    simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, kk, hkk, rfl⟩

theorem joinC_charF (kmax : ℕ) (f1 f2 f3 : Finset ℕ → ℕ) : ∀ r : AR,
    AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, f3 n.bag + S.card = f1 n.bag + f2 n.bag ∧ S.card ≤ f1 n.bag ∧
      f3 n.bag ≤ kmax) r →
    ∃ c ∈ joinC kmax (AR.charF f1 r) (AR.charF f2 r), DomC c (AR.charF f3 r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    intro h
    obtain ⟨⟨hne, hn⟩, hks⟩ := (AR.all_run _ S c ks).1 h
    obtain ⟨kk, hkk, hdk⟩ := joinKids_charF kmax f1 f2 f3 ks (fun k hk => ih k hk (hks k hk))
    have hzip : zadd (c.map (fun n => f1 n.bag)) (c.map (fun n => f2 n.bag)) =
        c.map (fun n => f1 n.bag + f2 n.bag) := zadd_map c _ _
    have he3 : (zadd (c.map (fun n => f1 n.bag)) (c.map (fun n => f2 n.bag))).map (· - S.card) =
        c.map (fun n => f3 n.bag) := by
      rw [hzip, List.map_map]
      apply List.map_congr_left
      intro n hn'
      have := (hn n hn').1
      simp only [Function.comp]
      omega
    obtain ⟨d, hd, hdom⟩ := join_seq (s := S.card) (kmax := kmax) (e1 := c.map (fun n => f1 n.bag))
      (e2 := c.map (fun n => f2 n.bag)) (by simp) (by simpa using hne)
      (by intro x hx; obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hx; exact (hn n hn').2.1)
      (by
        rw [he3]
        intro x hx
        obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hx
        exact (hn n hn').2.2)
    rw [he3] at hdom
    refine ⟨node S d kk, ?_, ?_⟩
    · rw [AR.charF_run, AR.charF_run]
      unfold joinC
      rw [if_pos ⟨rfl, by simp⟩]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨kk, hkk, d, hd, rfl⟩
    · rw [AR.charF_run]
      exact ⟨rfl, hdom, hdk⟩

/-! ## `char_join_dom` -/

theorem NT.bag_subset_under : ∀ t : NT, t.bag ⊆ t.under := by
  intro t
  induction t with
  | leaf => simp [NT.bag, NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.bag, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ih hx)
  | forget v c ih =>
    intro x hx
    exact ih (Finset.mem_of_mem_erase hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.bag] at hx
    simp only [NT.under, Finset.mem_union]
    exact Or.inl (iha hx)

/-! ## `joinC_mono` -/

theorem CT.DomCL.length_eq : ∀ {a b : List CT}, DomCL a b → a.length = b.length
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by simp [CT.DomCL.length_eq h.2]

/-- Lemma 3.13 for the run sequences of the join. -/
theorem joinSeq_mono {y y' z z' : List ℕ} {s kmax : ℕ} (hy : Dom y y') (hz : Dom z z')
    {d' : List ℕ}
    (hd' : d' ∈ (((ringTypList y' z').map (fun d => d.map (· - s))).dedup.filter (fun d => d.all (· ≤ kmax)))) :
    ∃ d ∈ (((ringTypList y z).map (fun d => d.map (· - s))).dedup.filter (fun d => d.all (· ≤ kmax))),
      Dom d d' := by
  rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd'
  obtain ⟨⟨e', he', rfl⟩, hall⟩ := hd'
  have he'' := mem_ringTypList.1 he'
  have hy'ne : y' ≠ [] := by
    rintro rfl; simp [ringTyp] at he''
  obtain ⟨e0, ⟨u, v, hu, hv, hl, rfl⟩, rfl⟩ := (mem_ringTyp hy'ne).1 he''
  have h1 : Dom y u := hy.trans (domEquiv_of_ext hu).2
  have h2 : Dom z v := hz.trans (domEquiv_of_ext hv).2
  obtain ⟨y₀, hy₀, hdom⟩ := RingSum.dom_of_dom hl h1 h2
  have hyne : y ≠ [] := hy.ne_nil_left hy'ne
  have hd0 : typical y₀ ∈ ringTyp y z := (mem_ringTyp hyne).2 ⟨y₀, hy₀, rfl⟩
  have hdom' : Dom (typical y₀) (typical (zadd u v)) := dom_typical_iff.1 hdom
  refine ⟨(typical y₀).map (· - s), ?_, hdom'.map_mono (fun x y h => Nat.sub_le_sub_right h s)⟩
  rw [List.mem_filter, List.mem_dedup, List.mem_map]
  refine ⟨⟨typical y₀, mem_ringTypList.2 hd0, rfl⟩, ?_⟩
  rw [List.all_eq_true] at hall ⊢
  intro x hx
  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, hw, hzw⟩ := hdom'.exists_le hz0
  have := hall (w - s) (List.mem_map.2 ⟨w, hw, rfl⟩)
  simp only [decide_eq_true_eq] at this ⊢
  omega

mutual
theorem joinC_mono_aux_rec (kmax : ℕ) : ∀ (a a' b b' : CT), DomC a a' → DomC b b' →
    ∀ c' ∈ joinC kmax a' b', ∃ c ∈ joinC kmax a b, DomC c c'
  | node S y ks, node S' y' ks', node T z kt, node T' z' kt', ha, hb, c', hc => by
    obtain ⟨rfl, hy, hks⟩ := ha
    obtain ⟨rfl, hz, hkt⟩ := hb
    by_cases hcond : S = T ∧ ks'.length = kt'.length
    · unfold joinC at hc
      rw [if_pos hcond] at hc
      simp only [List.mem_flatMap, List.mem_map] at hc
      obtain ⟨kk', hkk', d', hd', rfl⟩ := hc
      obtain ⟨kk, hkk, hdkk⟩ := joinKids_mono_aux_rec kmax ks ks' kt kt' hks hkt kk' hkk'
      obtain ⟨d, hd, hdom⟩ := joinSeq_mono hy hz hd'
      refine ⟨node S d kk, ?_, rfl, hdom, hdkk⟩
      unfold joinC
      rw [if_pos ⟨hcond.1, by rw [hks.length_eq, hkt.length_eq]; exact hcond.2⟩]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨kk, hkk, d, hd, rfl⟩
    · unfold joinC at hc
      rw [if_neg hcond] at hc
      simp at hc
theorem joinKids_mono_aux_rec (kmax : ℕ) : ∀ (ks ks' kt kt' : List CT), DomCL ks ks' → DomCL kt kt' →
    ∀ kk' ∈ joinKids kmax ks' kt', ∃ kk ∈ joinKids kmax ks kt, DomCL kk kk'
  | [], [], [], [], _, _, kk', h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [joinKids], trivial⟩
  | k :: ks, k' :: ks', l :: kt, l' :: kt', ha, hb, kk', h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c', hc', kk'', hkk'', rfl⟩ := h
    obtain ⟨c, hc, hdc⟩ := joinC_mono_aux_rec kmax k k' l l' ha.1 hb.1 c' hc'
    obtain ⟨kk, hkk, hdk⟩ := joinKids_mono_aux_rec kmax ks ks' kt kt' ha.2 hb.2 kk'' hkk''
    refine ⟨c :: kk, ?_, hdc, hdk⟩
    simp only [joinKids, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, kk, hkk, rfl⟩
  | [], [], _ :: _, _ :: _, _, hb, _, h => by simp [joinKids] at h
  | [], [], [], _ :: _, _, hb, _, h => by exact absurd hb (by simp [DomCL])
  | [], [], _ :: _, [], _, hb, _, h => by exact absurd hb (by simp [DomCL])
  | [], _ :: _, _, _, ha, _, _, _ => by exact absurd ha (by simp [DomCL])
  | _ :: _, [], _, _, ha, _, _, _ => by exact absurd ha (by simp [DomCL])
  | _ :: _, _ :: _, [], _ :: _, _, hb, _, _ => by exact absurd hb (by simp [DomCL])
  | _ :: _, _ :: _, _ :: _, [], _, hb, _, _ => by exact absurd hb (by simp [DomCL])
  | _ :: _, _ :: _, [], [], _, _, _, h => by simp [joinKids] at h
end

theorem joinC_mono_aux_pair : (type_of% @joinC_mono_aux_rec) ∧ (type_of% @joinKids_mono_aux_rec) :=
  ⟨@joinC_mono_aux_rec, @joinKids_mono_aux_rec⟩

theorem joinC_mono_aux : type_of% @joinC_mono_aux_rec := joinC_mono_aux_pair.1

/-- Lemma 3.13 lifted to characteristics. -/
theorem joinC_mono (kmax : ℕ) {a a' b b' : CT} (ha : DomC a a') (hb : DomC b b') :
    ∀ c' ∈ CT.joinC kmax a' b', ∃ c ∈ CT.joinC kmax a b, DomC c c' :=
  joinC_mono_aux kmax a a' b b' ha hb

end Lax689794Proofs.Chars

end SourceModule21

-- Lax689794Proofs.Chars.AnalyzeRT
section SourceModule22

/-!
# The analysis and its inverse (C3 infrastructure for `mergeReal_spec`)

* `Jk B S J` — `J` is *junk* below a node of label `S`: its analysis is a leaf run with label `⊆ S`;
* `Canon B M` — the invariants of an analysis `analyze B t` (non-empty chains, labels, junk, unpruned kids, sorted
  kids, a leaf run has a one-node chain);
* `analyze_canon : Canon B (analyze B t)` and `analyze_toRT : Canon B M → analyze B (M.toRT) = M`: reassembling a
  canonical analysis and analysing again gives it back.  Consequently `(analyze B t).toRT.char B = t.char B`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## `toRT` basics -/

theorem AR.toRTL_eq (ks : List AR) : AR.toRTL ks = ks.map AR.toRT := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [AR.toRTL, ih]

theorem AR.toRT_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.toRT (.run S c ks) = AR.chainToRT c (ks.map AR.toRT) := by
  simp [AR.toRT, AR.toRTL_eq]

/-! ## sorting -/

theorem sortAR_pairwise (S : Finset ℕ) (l : List AR) :
    (sortAR S l).Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) := by
  have := List.pairwise_mergeSort (le := fun a b : AR => decide (CT.key S a.char ≤ CT.key S b.char))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortAR] using this

theorem sortAR_of_pairwise {S : Finset ℕ} {l : List AR}
    (h : l.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) : sortAR S l = l := by
  unfold sortAR
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem mem_sortAR {S : Finset ℕ} {l : List AR} {r : AR} : r ∈ sortAR S l ↔ r ∈ l :=
  (List.mergeSort_perm _ _).mem_iff

/-! ## canonical analyses -/

/-- `J` is junk below a node with label `S`. -/
def Jk (B S : Finset ℕ) (J : RT) : Prop := (analyze B J).isLeaf = true ∧ (analyze B J).S ⊆ S

/-- A kid `k` of a run with label `S` is *pruned* (junk) iff this Boolean holds. -/
def prunedB (S : Finset ℕ) (k : AR) : Bool := k.isLeaf && decide (k.S ⊆ S)

mutual
/-- The invariants of an analysis. -/
def Canon (B : Finset ℕ) : AR → Prop
  | .run S c ks =>
    c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
    (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧ CanonL B ks
def CanonL (B : Finset ℕ) : List AR → Prop
  | [] => True
  | k :: ks => Canon B k ∧ CanonL B ks
end

theorem canonL_iff (B : Finset ℕ) : ∀ ks : List AR, CanonL B ks ↔ ∀ k ∈ ks, Canon B k
  | [] => by simp [CanonL]
  | k :: ks => by simp [CanonL, canonL_iff B ks]

theorem canon_run (B S : Finset ℕ) (c : List CNode) (ks : List AR) :
    Canon B (.run S c ks) ↔
      c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
      (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
      ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧
      ∀ k ∈ ks, Canon B k := by
  simp only [Canon, canonL_iff]

theorem prunedB_false_of_not {S : Finset ℕ} {k : AR} (h : (!(k.isLeaf && decide (k.S ⊆ S))) = true) :
    prunedB S k = false := by
  unfold prunedB
  cases hb : (k.isLeaf && decide (k.S ⊆ S)) <;> simp_all

theorem not_of_prunedB_false {S : Finset ℕ} {k : AR} (h : prunedB S k = false) :
    (!(k.isLeaf && decide (k.S ⊆ S))) = true := by
  unfold prunedB at h; simp [h]

theorem mkNode_canon (B S X : Finset ℕ) (junk : List RT) (core : List AR) (hS : X ∩ B = S)
    (hjunk : ∀ J ∈ junk, Jk B S J) (hcore : ∀ r ∈ core, Canon B r) (hunp : ∀ r ∈ core, prunedB S r = false) :
    Canon B (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, canon_run]
    refine ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩
    intro n hn
    simp only [List.mem_singleton] at hn
    subst hn
    exact ⟨hS, hjunk⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    have hu := hunp k (by simp)
    obtain ⟨S', c, ks⟩ := k
    rw [canon_run] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
    by_cases h : S' = S
    · subst h
      simp only [AR.S, AR.chain, AR.kids, if_true, canon_run]
      refine ⟨by simp, ?_, h3, h4, h5, ?_, h7⟩
      · intro n hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨hS, hjunk⟩
        · exact h2 n hn
      · intro hks
        exfalso
        subst hks
        simp [prunedB, AR.isLeaf, AR.kids, AR.S] at hu
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, canon_run]
      refine ⟨by simp, ?_, ?_, ?_, by simp, by simp, ?_⟩
      · intro n hn
        simp only [List.mem_singleton] at hn
        subst hn
        exact ⟨hS, hjunk⟩
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; exact hu
      · intro k' hk'
        simp only [List.cons.injEq, and_true] at hk'
        subst hk'; exact h
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; rw [canon_run]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · simp only [mkNode, canon_run]
    have hmem : ∀ r, r ∈ sortAR S (k :: k2 :: t) ↔ r ∈ k :: k2 :: t := fun r => mem_sortAR
    refine ⟨by simp, ?_, ?_, ?_, sortAR_pairwise S _, by simp [sortAR, ← List.length_eq_zero_iff, List.length_mergeSort], ?_⟩
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨hS, hjunk⟩
    · intro r hr; exact hunp r ((hmem r).1 hr)
    · intro k' hk'
      have hl := (List.mergeSort_perm (k :: k2 :: t)
        (fun a b => decide (CT.key S a.char ≤ CT.key S b.char))).length_eq
      have : (sortAR S (k :: k2 :: t)).length = 1 := by rw [hk']; rfl
      unfold sortAR at this
      simp at this hl
    · intro r hr; exact hcore r ((hmem r).1 hr)

theorem analyze_canon (B : Finset ℕ) : ∀ t : RT, Canon B (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    apply mkNode_canon _ _ _ _ _ rfl
    · intro J hJ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hJ
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      simpa [Jk, Bool.and_eq_true] using hp2
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      exact ih k hk
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      exact prunedB_false_of_not hp2

/-! ## the inverse -/

theorem analyze_chainToRT (B S : Finset ℕ) (kids : List AR)
    (hinv : ∀ k ∈ kids, analyze B (AR.toRT k) = k) (hunp : ∀ k ∈ kids, prunedB S k = false)
    (hsingle : ∀ k, kids = [k] → k.S ≠ S)
    (hsort : kids.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) :
    ∀ c : List CNode, c ≠ [] → (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) →
      (2 ≤ c.length → kids ≠ []) →
      analyze B (AR.chainToRT c (kids.map AR.toRT)) = .run S c kids := by
  intro c
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons n r ih =>
    intro _ hc hlen
    obtain ⟨hn1, hn2⟩ := hc n (by simp)
    -- the junk part of the kid list
    have hjunkP : ∀ p ∈ n.junk.map (fun J => (J, analyze B J)), prunedB S p.2 = true := by
      intro p hp
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := hn2 J hJ
      simp [prunedB, h1, h2]
    have hkidsP : ∀ p ∈ kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))), prunedB S p.2 = false := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      simp only [hinv k hk]
      exact hunp k hk
    -- analysis of `node n.bag L` when `L` is `junk ++ tail`
    have key : ∀ tailT : List RT, ∀ tailP : List (RT × AR),
        tailP = tailT.map (fun t => (t, analyze B t)) →
        (∀ p ∈ tailP, prunedB S p.2 = false) →
        analyze B (RT.node n.bag (n.junk ++ tailT)) =
          mkNode S n.bag n.junk (tailP.map Prod.snd) := by
      intro tailT tailP hP hpr
      rw [analyze_node, analyzeNode_eq, List.map_append, ← hP, hn1]
      have e1 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => p.2.isLeaf && decide (p.2.S ⊆ S)) = n.junk.map (fun J => (J, analyze B J)) := by
        rw [List.filter_append]
        rw [List.filter_eq_self.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hpr p hp)]
        simp
      have e2 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S))) = tailP := by
        rw [List.filter_append]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_self.2 (by intro p hp; exact not_of_prunedB_false (hpr p hp))]
        simp
      rw [e1, e2]
      have e3 : List.map (Prod.fst ∘ fun J => (J, analyze B J)) n.junk = n.junk := by
        simp [Function.comp_def]
      rw [List.map_map, e3]
    cases r with
    | nil =>
      simp only [AR.chainToRT]
      rw [key (kids.map AR.toRT) (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))))
        (by rw [List.map_map]; rfl) hkidsP]
      have : (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k)))).map Prod.snd = kids := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id kids]
        exact List.map_congr_left (fun k hk => hinv k hk)
      rw [this]
      rcases kids with _ | ⟨k, _ | ⟨k2, t⟩⟩
      · simp [mkNode]
      · simp only [mkNode]
        have := hsingle k rfl
        simp only [this, if_false]
      · simp only [mkNode]
        rw [sortAR_of_pairwise hsort]
    | cons m r' =>
      simp only [AR.chainToRT]
      have hk : kids ≠ [] := hlen (by simp)
      have hsub := ih (by simp) (fun n' hn' => hc n' (List.mem_cons_of_mem _ hn'))
        (fun h => hk)
      have hne : ∀ p ∈ [(AR.chainToRT (m :: r') (kids.map AR.toRT),
          analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))], prunedB S p.2 = false := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [hsub, prunedB, AR.isLeaf, AR.kids]
        cases kids with
        | nil => exact absurd rfl hk
        | cons k ks => simp
      have := key [AR.chainToRT (m :: r') (kids.map AR.toRT)]
        [(AR.chainToRT (m :: r') (kids.map AR.toRT), analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))]
        rfl hne
      rw [this]
      simp only [List.map_cons, List.map_nil, hsub, mkNode, AR.S, AR.chain, AR.kids, if_true]

theorem analyze_toRT (B : Finset ℕ) : ∀ M : AR, Canon B M → analyze B (AR.toRT M) = M := by
  intro M
  induction M using AR.ind with
  | _ S c ks ih =>
    intro h
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.toRT_run]
    apply analyze_chainToRT B S ks (fun k hk => ih k hk (h7 k hk)) h3 h4 h5 c h1 h2
    intro hl hks
    have := h6 hks
    omega

/-! ## the reassembled analysis is the same tree up to the order of the kids -/

theorem analyze_node_shape (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) =
      mkNode (X ∩ B) X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)))
        ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) := by
  rw [analyze_node, analyzeNode_eq]
  congr 1
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)) ∘ (fun k => (k, analyze B k)) =
        fun k => prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    conv_rhs => rw [← List.map_id (ks.filter _)]
    exact List.map_congr_left (fun _ _ => rfl)
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))) ∘ (fun k => (k, analyze B k)) =
        fun k => !prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    exact List.map_congr_left (fun _ _ => rfl)

theorem toRT_mkNode (S X : Finset ℕ) (junk : List RT) (core : List AR) (hne : ∀ k ∈ core, k.chain ≠ []) :
    ∃ core' : List AR, core'.Perm core ∧ AR.toRT (mkNode S X junk core) = RT.node X (junk ++ core'.map AR.toRT) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · exact ⟨[], List.Perm.refl _, by simp [mkNode, AR.toRT_run, AR.chainToRT]⟩
  · refine ⟨[k], List.Perm.refl _, ?_⟩
    have hk := hne k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      obtain ⟨c0, r, rfl⟩ := List.exists_cons_of_ne_nil hk
      simp [mkNode, AR.toRT_run, AR.chainToRT, AR.S, AR.chain, AR.kids]
    · have : (AR.run S' c ks).S ≠ S := h
      simp [mkNode, this, AR.toRT_run, AR.chainToRT]
  · refine ⟨sortAR S (k :: k2 :: t), (List.mergeSort_perm _ _), ?_⟩
    simp [mkNode, AR.toRT_run, AR.chainToRT]

theorem chain_ne_nil_analyze (B : Finset ℕ) (t : RT) : (analyze B t).chain ≠ [] := by
  have := (analyze_all B t).here
  exact this.1

theorem toRT_analyze_shape (B X : Finset ℕ) (ks : List RT) :
    ∃ core' : List AR, core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) ∧
      AR.toRT (analyze B (.node X ks)) =
        RT.node X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT) := by
  rw [analyze_node_shape]
  apply toRT_mkNode
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
  exact chain_ne_nil_analyze B k

theorem rootBag_toRT_analyze (B : Finset ℕ) (t : RT) : (AR.toRT (analyze B t)).rootBag = t.rootBag := by
  cases t with
  | node X ks =>
    obtain ⟨core', _, e⟩ := toRT_analyze_shape B X ks
    rw [e]; rfl

/-- membership of a kid of the reassembled analysis -/
theorem mem_toRT_analyze_kids (B X : Finset ℕ) (ks : List RT) {core' : List AR}
    (hp : core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B))) {K : RT} :
    K ∈ ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT ↔
      ∃ k ∈ ks, K = (if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)) := by
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨hk, hp1⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨K, hk, by simp [hp1]⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hp.mem_iff).1 hr)
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
      refine ⟨k, hk1, ?_⟩
      have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not hk2
      simp [this]
  · rintro ⟨k, hk, rfl⟩
    by_cases h : prunedB (X ∩ B) (analyze B k) = true
    · left; exact ⟨by simpa [h] using hk, by simp [h]⟩
    · right
      have h' : prunedB (X ∩ B) (analyze B k) = false := by simpa using h
      refine ⟨analyze B k, (hp.mem_iff).2 (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hk, by simp [h']⟩, rfl⟩), ?_⟩
      simp [h']

theorem verts_toRT_analyze (B : Finset ℕ) : ∀ t : RT, (AR.toRT (analyze B t)).verts = t.verts := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    ext x
    rw [RT.verts_node, RT.verts_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

theorem mem_bags_toRT_analyze (B : Finset ℕ) : ∀ (t : RT) (Y : Finset ℕ),
    Y ∈ (AR.toRT (analyze B t)).bags ↔ Y ∈ t.bags := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro Y
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e, RT.bags_node, RT.bags_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

/-! ### `Conn` is invariant under this rearrangement -/

theorem conn_node_rearr {X : Finset ℕ} {ks L : List RT} (ψ : RT → RT)
    (hv : ∀ k ∈ ks, (ψ k).verts = k.verts) (hr : ∀ k ∈ ks, (ψ k).rootBag = k.rootBag)
    (hc : ∀ k ∈ ks, k.Conn → (ψ k).Conn) (hperm : L.Perm (ks.map ψ)) (h : (RT.node X ks).Conn) :
    (RT.node X L).Conn := by
  obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
  rw [RT.conn_node_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    exact hc k hk (h1 k hk)
  · intro K hK v hvX hvK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    rw [hv k hk] at hvK
    rw [hr k hk]
    exact h2 k hk v hvX hvK
  · have hsymm : ∀ {x y : RT}, (∀ v ∈ x.verts, v ∈ y.verts → v ∈ X) → (∀ v ∈ y.verts, v ∈ x.verts → v ∈ X) :=
      fun hxy v hy hx => hxy v hx hy
    rw [List.Perm.pairwise_iff hsymm hperm]
    rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 h3).imp ?_
    rintro a b ⟨ha, hb, hab⟩ v hva hvb
    rw [hv a ha] at hva
    rw [hv b hb] at hvb
    exact hab v hva hvb

theorem conn_toRT_analyze (B : Finset ℕ) : ∀ t : RT, t.Conn → (AR.toRT (analyze B t)).Conn := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro h
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    let ψ : RT → RT := fun k => if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)
    have hks := (RT.conn_node_iff X ks).1 h
    apply conn_node_rearr (ks := ks) ψ ?_ ?_ ?_ ?_ h
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, verts_toRT_analyze]
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, rootBag_toRT_analyze]
    · intro k hk hck
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh, hck]
      · simp only [ψ, hh]
        exact ih k hk hck
    · -- L ~ ks.map ψ
      have h1 : (ks.map ψ).Perm ((ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ ++
          (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ) :=
        (((List.filter_append_perm (fun k => prunedB (X ∩ B) (analyze B k)) ks).map ψ).symm).trans
          (by rw [List.map_append])
      refine List.Perm.trans ?_ h1.symm
      have e1 : (ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ =
          ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) := by
        conv_rhs => rw [← List.map_id (ks.filter _)]
        apply List.map_congr_left
        intro k hk
        simp [ψ, (List.mem_filter.1 hk).2]
      have e2 : (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ =
          ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)).map AR.toRT := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not (List.mem_filter.1 hk).2
        simp [ψ, this]
      rw [e1, e2]
      exact List.Perm.append_left _ (hp.map AR.toRT)

theorem width_toRT_analyze {t : RT} {w : ℕ} (B : Finset ℕ) (h : t.Width w) : (AR.toRT (analyze B t)).Width w :=
  fun X hX => h X ((mem_bags_toRT_analyze B t X).1 hX)

end Lax689794Proofs.Chars

end SourceModule22

-- Lax689794Proofs.Chars.CountRuns
section SourceModule23

/-!
# Counting characteristics (1): a well-formed characteristic has at most `(2b+2)²` runs

`CT.Wf.count_le : t.count ≤ runBound B.card` (`PLAN.md §d`).  The proof is by a potential argument on the run tree:

* `leaves t` is the number of leaf runs.  A non-root leaf run owns a vertex (`Good`: its label is not inside its
  parent's), the kids of a run own disjoint sets of vertices (`Conn`): `leaves t ≤ |verts t \ t.S|` for a
  non-leaf run `t` (`leaves_le_of_kids_ne_nil`);
* `φ t = |verts t| + |verts t \ t.S|` never increases when going to a kid, and **strictly decreases** when
  going to the only kid of a run (`Good`: its label differs; a vertex leaves, or a vertex enters), because
  `v ∈ S`, `v ∈ verts k` ⇒ `v ∈ k.S` (`Conn`);
* by induction, `count t + (p + 1) ≤ 2 · leaves t · (p + 1)` for all `p ≥ φ t` (`count_add_le`), i.e.
  `count t ≤ (2 L − 1)(φ + 1)`; with `L ≤ b`, `φ ≤ 2b` this is `count ≤ 2b (2b + 1) ≤ (2b + 2)²`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## an induction principle and the list views -/

/-- Structural induction over the nested inductive `CT`. -/
theorem ind {P : CT → Prop} (h : ∀ S y ks, (∀ k ∈ ks, P k) → P (.node S y ks)) (t : CT) : P t := by
  refine CT.rec (motive_1 := P) (motive_2 := fun ks => ∀ k ∈ ks, P k) ?_ ?_ ?_ t
  · intro S y ks ih
    exact h S y ks ih
  · intro k hk
    simp at hk
  · intro k ks ihk ihks x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihk
    · exact ihks x hx

theorem mem_verts_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} {v : ℕ} :
    v ∈ verts (.node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts, mem_vertsL]

theorem subset_verts (t : CT) : t.S ⊆ t.verts := by
  cases t with
  | node S y ks => intro v hv; exact mem_verts_node.2 (Or.inl hv)

theorem verts_subset_of_mem {S : Finset ℕ} {y : List ℕ} {ks : List CT} {k : CT} (hk : k ∈ ks) :
    k.verts ⊆ (CT.node S y ks).verts := by
  intro v hv
  exact mem_verts_node.2 (Or.inr ⟨k, hk, hv⟩)

theorem goodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

theorem connL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The local facts of `Good` that the counting uses. -/
theorem Good.leaf_kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, k.kids = [] → ¬ k.S ⊆ S := by
  unfold Good at h; exact h.2.2.2.2.2.1

theorem Good.kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, Good B k := by
  unfold Good at h; exact goodL_iff.1 h.2.2.2.2.2.2.2.2

theorem Good.label_sub {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) : S ⊆ B := by
  unfold Good at h; exact h.1

theorem Conn.kids {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, Conn k := by
  unfold Conn at h; exact connL_iff.1 h.1

theorem Conn.down {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S := by
  unfold Conn at h; exact h.2.1

theorem Conn.disj {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) := by
  unfold Conn at h; exact h.2.2

/-! ## leaves -/

mutual
/-- Number of leaf runs. -/
def leaves : CT → ℕ
  | node _ _ ks => if ks.isEmpty then 1 else leavesL ks
def leavesL : List CT → ℕ
  | [] => 0
  | k :: ks => leaves k + leavesL ks
end

theorem leaves_pos (t : CT) : 1 ≤ leaves t := by
  induction t using ind with
  | h S y ks ih =>
    unfold leaves
    cases ks with
    | nil => simp
    | cons k ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, leavesL]
      have := ih k (by simp)
      omega

theorem leaves_node_nil (S : Finset ℕ) (y : List ℕ) : leaves (.node S y []) = 1 := by
  simp [leaves]

theorem leaves_node_ne_nil (S : Finset ℕ) (y : List ℕ) (ks : List CT) (h : ks ≠ []) :
    leaves (.node S y ks) = leavesL ks := by
  cases ks with
  | nil => exact absurd rfl h
  | cons k ks => simp [leaves]

/-! ### the number of leaves -/

theorem leavesL_le {S : Finset ℕ} : ∀ {ks : List CT},
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) →
    (∀ k ∈ ks, leaves k ≤ (k.verts \ S).card) → leavesL ks ≤ ((vertsL ks) \ S).card
  | [], _, _ => by simp [leavesL, vertsL]
  | k :: ks, hp, hl => by
    have hp' := List.pairwise_cons.1 hp
    have h1 := hl k (by simp)
    have h2 := leavesL_le hp'.2 (fun k' hk' => hl k' (by simp [hk']))
    have hdisj : Disjoint (k.verts \ S) ((vertsL ks) \ S) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_sdiff] at hv1 hv2
      obtain ⟨k', hk', hv'⟩ := mem_vertsL.1 hv2.1
      exact hv1.2 (hp'.1 k' hk' v hv1.1 hv')
    have hunion : (vertsL (k :: ks)) \ S = (k.verts \ S) ∪ ((vertsL ks) \ S) := by
      simp [vertsL, Finset.union_sdiff_distrib]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    simp only [leavesL]
    omega

/-- A kid of a run with label `S` has at most as many leaves as vertices it owns. -/
theorem leaves_le_owned {B S : Finset ℕ} {k : CT}
    (hg : Good B k) (hc : Conn k) (hleaf : k.kids = [] → ¬ k.S ⊆ S)
    (hdown : ∀ v ∈ S, v ∈ verts k → v ∈ k.S)
    (hrec : k.kids ≠ [] → leaves k ≤ (k.verts \ k.S).card) :
    leaves k ≤ (k.verts \ S).card := by
  by_cases hk : k.kids = []
  · have hn := hleaf hk
    rw [Finset.subset_iff] at hn
    push Not at hn
    obtain ⟨v, hv, hvS⟩ := hn
    have : 1 ≤ (k.verts \ S).card := by
      apply Finset.card_pos.2
      exact ⟨v, Finset.mem_sdiff.2 ⟨subset_verts k hv, hvS⟩⟩
    have hl : leaves k = 1 := by
      cases k with
      | node S' y ks => simp only [kids] at hk; subst hk; exact leaves_node_nil _ _
    omega
  · refine le_trans (hrec hk) (Finset.card_le_card ?_)
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨hv.1, fun hS => hv.2 (hdown v hS hv.1)⟩

/-- **Leaves are owned**: a non-leaf run has at most as many leaf runs as vertices outside its label. -/
theorem leaves_le_of_kids_ne_nil {B : Finset ℕ} (t : CT) :
    Good B t → Conn t → t.kids ≠ [] → leaves t ≤ (t.verts \ t.S).card := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hc hne
    have hne' : ks ≠ [] := hne
    rw [leaves_node_ne_nil S y ks hne']
    have hkids := fun k hk => leaves_le_owned (S := S) (hg.kids k hk) (hc.kids k hk) (hg.leaf_kids k hk)
      (hc.down k hk) (fun hne2 => ih k hk (hg.kids k hk) (hc.kids k hk) hne2)
    refine le_trans (leavesL_le hc.disj hkids) ?_
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨?_, hv.2⟩
    obtain ⟨k, hk, hvk⟩ := mem_vertsL.1 hv.1
    exact verts_subset_of_mem hk hvk

/-! ## the potential -/

/-! ## the count -/

end CT

end Lax689794Proofs.Chars

end SourceModule23

-- Lax689794Proofs.Chars.CountTables
section SourceModule24

/-! ### `Lax689794Proofs.Seq.Count` -/

/-!
# Lemma 3.5: the number of typical sequences (Bodlaender–Kloks)

`typicalSeqs L` is the finite set of non-empty typical sequences with entries in `{0, …, L}`
(the sequences `τ a` for non-empty `a` over `{0, …, L}`).  It is computable: all lists over
`{0, …, L}` of length `≤ 2 L + 1` are enumerated (this is complete by Lemma 3.3 (ii)) and
filtered by `typical l = l`.

`card_typicalSeqs_le : 3 * (typicalSeqs L).card ≤ 8 * 4 ^ L` (the paper: at most `8/3 · 2^{2L}`).
The proof follows the paper's idea: a non-empty normal form `n` contains its minimum `m` exactly
once, `n = P ++ m :: Q`, or its maximum exactly once; then `n` is determined by `m` together with
the *sets* of values of `P` and `Q` (uniqueness of spirals), which gives an injection into a set
of cardinality `Σ_m 4^{L-m}` (resp. `Σ_M 4^M`).
-/

/-! ### The enumeration -/

/-! ### The injection -/

/-! ### Remark 3.4: the bound of Lemma 3.3 (ii) is sharp

The sequence `… (L-2) 2 (L-1) 1 L 0 L 1 (L-1) 2 (L-2) …` is a normal form of length `2 L + 1`
with maximum `L`.  Position `i ≤ 2 L` has distance `d = |i - L|` from the centre and value
`d / 2` if `d` is even, `L - (d - 1) / 2` if `d` is odd. -/

/-! ### `Lax689794Proofs.Chars.CountCard` -/

section

/-!
# Counting characteristics (2): the number of well-formed characteristics

`wf_finite` and `card_wf_le : #{t | Wf B kmax t} ≤ charBound |B| kmax`.

A characteristic is written as a **bracket word** over the alphabet `Tok = Option (label × sequence)`:
`enc (node S y ks) = some (S, y) :: (enc ks ++ [none])`, i.e. a run opens with its data and closes with `none`.
This is a prefix code (`enc_prefix`), so `enc` is injective.  A well-formed characteristic has `≤ M = (2b+2)²` runs
(`Wf.count_le`), hence its word has length `≤ 2M`, over the alphabet `none`, or `some (S, y)` with `S ⊆ B` and `y` a
non-empty typical sequence with entries `≤ kmax`.  There are at most `(2^b · (8/3) 4^kmax + 2)^{2M}` such words, and
`2^b·(8/3)·4^kmax + 2 ≤ 2^{2b + 2kmax + 4}` gives `charBound` (with room to spare).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## lists of bounded length over a finite alphabet -/

/-! ## bracket words of characteristics -/

namespace CT

/-! ## the alphabet -/

theorem maxEntry_le_maxEntryL : ∀ {ks : List CT} {k : CT}, k ∈ ks → maxEntry k ≤ maxEntryL ks
  | [], k, h => by simp at h
  | k' :: ks, k, h => by
    simp only [maxEntryL]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (maxEntry_le_maxEntryL h) (le_max_right _ _)

/-! ## the numeric bound -/

end CT

/-! ## the theorems -/

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.CountTables` -/

section

/-!
# Counting characteristics (3): table sizes and the closed form of `charBound`

* `charBound_le : charBound (l+1) (k+1) ≤ 2^(720 l³)` for `k < l`, `1 ≤ l` (the exponent is
  `16 (l+2)² (l+k+4) ≤ 16 · 9 l² · 5 l`);
* `tables_length_le`, `tables_length_le_of_width`: every table has at most `charBound (l+1) (k+1)` entries, because it is
  duplicate-free and consists of well-formed characteristics.  The latter fact (`tables_wf`, preservation of `CT.Wf` by
  `forgetC`/`joinC`/`introC`) is proved elsewhere; here it is the explicit hypothesis `TablesWf`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## `charBound` -/

/-! ## tables -/

theorem bag_card_le_of_width {nt : NT} {l : ℕ} (hw : nt.toRT.Width l) : nt.bag.card ≤ l + 1 :=
  hw nt.bag (by cases nt <;> simp [NT.toRT, RT.bags, NT.bag])

end Lax689794Proofs.Chars

end

end SourceModule24

-- Lax689794Proofs.Chars.NormConn
section SourceModule25

/-!
# `Conn` and `norm` (work package C1)

* `Conn_relabel_erase`, `verts_relabel_erase` — forgetting a vertex keeps connectedness;
* `collapse` — a connected run tree all of whose vertices lie in its root label normalises to one leaf run;
* `Conn_norm` — `norm` preserves connectedness;
* `survivors_keys_distinct` — the un-pruned normalised kids of a connected run have pairwise distinct keys
  (this is why the sorting of `norm` is canonical on connected trees).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem ConnL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The clauses of `Conn (node S y ks)`. -/
def KidsConn (S : Finset ℕ) (ks : List CT) : Prop :=
  ConnL ks ∧ (∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S)

theorem conn_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} : Conn (node S y ks) ↔ KidsConn S ks := Iff.rfl

/-! ## forgetting a vertex -/

theorem S_relabel (f : Finset ℕ → Finset ℕ) (q : CT) : (relabel f q).S = f q.S := by
  cases q; rfl

mutual
theorem mem_verts_relabel_erase_rec (x : ℕ) : ∀ (q : CT) (v : ℕ),
    v ∈ verts (relabel (fun S => S.erase x) q) ↔ v ≠ x ∧ v ∈ verts q
  | node S y ks, v => by
    rw [relabel_node, mem_verts, mem_verts, Finset.mem_erase, ← mem_vertsL, ← mem_vertsL,
      ← relabelL_eq_map, mem_vertsL_relabelL_rec x ks v]
    tauto
theorem mem_vertsL_relabelL_rec (x : ℕ) : ∀ (ks : List CT) (v : ℕ),
    v ∈ vertsL (relabelL (fun S => S.erase x) ks) ↔ v ≠ x ∧ v ∈ vertsL ks
  | [], v => by simp [relabelL, vertsL]
  | k :: ks, v => by
    rw [relabelL, vertsL, vertsL, Finset.mem_union, Finset.mem_union, mem_verts_relabel_erase_rec x k v,
      mem_vertsL_relabelL_rec x ks v]
    tauto
end

theorem mem_verts_relabel_erase_pair : (type_of% @mem_verts_relabel_erase_rec) ∧ (type_of% @mem_vertsL_relabelL_rec) :=
  ⟨@mem_verts_relabel_erase_rec, @mem_vertsL_relabelL_rec⟩

theorem mem_verts_relabel_erase : type_of% @mem_verts_relabel_erase_rec := mem_verts_relabel_erase_pair.1

theorem verts_relabel_erase (x : ℕ) (q : CT) :
    verts (relabel (fun S => S.erase x) q) = (verts q).erase x := by
  ext v; rw [mem_verts_relabel_erase, Finset.mem_erase]

mutual
theorem conn_relabel_erase_rec (x : ℕ) : ∀ q : CT, Conn q → Conn (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    have hL := connL_relabelL_erase_rec x ks h.1
    rw [relabel_node, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [← relabelL_eq_map]; exact hL
    · intro k' hk' v hv hvk
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      rw [S_relabel, Finset.mem_erase]
      rw [Finset.mem_erase] at hv
      rw [mem_verts_relabel_erase] at hvk
      exact ⟨hv.1, h.2.1 k hk v hv.2 hvk.2⟩
    · rw [List.pairwise_map]
      refine h.2.2.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_relabel_erase] at hva hvb
      rw [Finset.mem_erase]
      exact ⟨hva.1, hab v hva.2 hvb.2⟩
theorem connL_relabelL_erase_rec (x : ℕ) : ∀ ks : List CT, ConnL ks → ConnL (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_relabel_erase_rec x k h.1, connL_relabelL_erase_rec x ks h.2⟩
end

theorem conn_relabel_erase_pair : (type_of% @conn_relabel_erase_rec) ∧ (type_of% @connL_relabelL_erase_rec) :=
  ⟨@conn_relabel_erase_rec, @connL_relabelL_erase_rec⟩

theorem conn_relabel_erase : type_of% @conn_relabel_erase_rec := conn_relabel_erase_pair.1

/-! ## collapse -/

mutual
/-- A connected run tree whose vertices all lie in its root label normalises to a single leaf run. -/
theorem norm_collapse : ∀ q : CT, Conn q → verts q ⊆ q.S → norm q = node q.S (q.y.take 1) []
  | node S y ks, h, hv => by
    rw [norm_node']
    have hk : ((ks.map norm).filter (keep S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
      have hvk : verts k ⊆ k.S := fun v hvv =>
        h.2.1 k hk v (hv (verts_le_of_kid (q := node S y ks) hk hvv)) hvv
      have h1 : (norm k).kids = [] := by rw [norm_collapseL ks h.1 k hk hvk]; rfl
      have h2 : (norm k).S ⊆ S := by
        rw [S_norm]
        exact (S_le_verts k).trans ((verts_le_of_kid (q := node S y ks) hk).trans hv)
      intro hkeep
      exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩
    rw [hk]; rfl
theorem norm_collapseL : ∀ ks : List CT, ConnL ks → ∀ k ∈ ks, verts k ⊆ k.S → norm k = node k.S (k.y.take 1) []
  | [], _, k, hk, _ => by simp at hk
  | k' :: ks, h, k, hk, hv => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e] at hv ⊢; exact norm_collapse k' h.1 hv
    · exact norm_collapseL ks h.2 k hk hv
end

theorem collapseL {ks : List CT} (h : ConnL ks) {k : CT} (hk : k ∈ ks) (hv : verts k ⊆ k.S) :
    (norm k).kids = [] := by
  rw [norm_collapseL ks h k hk hv]; rfl

/-! ## survivors have distinct keys -/

theorem key_norm (S : Finset ℕ) (k : CT) : key S (norm k) = key S k := by
  simp [key, verts_norm]

/-- A kid of a connected run that survives the pruning owns a vertex. -/
theorem owns_of_keep {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) {k : CT} (hk : k ∈ ks)
    (hkeep : keep S (norm k) = true) : (verts k \ S).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
  have hvk : verts k ⊆ k.S := fun v hv => h.2.1 k hk v (hne hv) hv
  have h1 := collapseL h.1 hk hvk
  have h2 : (norm k).S ⊆ S := by
    rw [S_norm]; exact (S_le_verts k).trans hne
  exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩

theorem survivors_keys_distinct {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    ((ks.map norm).filter (keep S)).Pairwise (fun a b => key S a ≠ key S b) := by
  rw [List.pairwise_filter, List.pairwise_map]
  refine h.2.2.imp_of_mem ?_
  intro a b ha hb hab hka hkb hkey
  rw [key_norm, key_norm] at hkey
  have hne := owns_of_keep h ha hka
  obtain ⟨u, hu⟩ := Finset.min_of_nonempty hne
  have hu' : u ∈ verts a \ S := Finset.mem_of_min hu
  have hu'' : u ∈ verts b \ S := Finset.mem_of_min (by unfold key at hkey; rw [← hkey]; exact hu)
  exact (Finset.mem_sdiff.1 hu').2 (hab u (Finset.mem_sdiff.1 hu').1 (Finset.mem_sdiff.1 hu'').1)

/-- Sorting a list with pairwise distinct keys gives strictly increasing keys. -/
theorem sortKids_strict {S : Finset ℕ} {F : List CT} (h : F.Pairwise (fun a b => key S a ≠ key S b)) :
    (sortKids S F).Pairwise (fun a b => key S a < key S b) := by
  have h1 : (sortKids S F).Pairwise (fun a b => key S a ≠ key S b) :=
    ((sortKids_perm S F).pairwise_iff (fun {x y} hxy => Ne.symm hxy)).2 h
  have h2 := sortKids_pairwise S F
  have := h1.and h2
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne b a)

/-! ## `norm` preserves `Conn` -/

theorem kidsConn_map_norm {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    (∀ n ∈ ks.map norm, ∀ v ∈ S, v ∈ verts n → v ∈ n.S) ∧
    (ks.map norm).Pairwise (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := by
  refine ⟨?_, ?_⟩
  · intro n hn v hv hvn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    rw [verts_norm] at hvn; rw [S_norm]; exact h.2.1 k hk v hv hvn
  · rw [List.pairwise_map]
    refine h.2.2.imp ?_
    intro a b hab v hva hvb
    rw [verts_norm] at hva hvb; exact hab v hva hvb

theorem conn_normF {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : KidsConn S ks)
    (hn : ConnL (ks.map norm)) : Conn (normF S y ((ks.map norm).filter (keep S))) := by
  obtain ⟨h2, h3⟩ := kidsConn_map_norm h
  have hcn := ConnL_iff.1 hn
  have hsub : ∀ n ∈ (ks.map norm).filter (keep S), n ∈ ks.map norm := fun n hn => (List.mem_filter.1 hn).1
  have h3' : ((ks.map norm).filter (keep S)).Pairwise
      (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := h3.sublist (List.filter_sublist)
  generalize (ks.map norm).filter (keep S) = F at hsub h3'
  match F, hsub, h3' with
  | [], _, _ => simp only [normF_nil, conn_node, KidsConn]; exact ⟨trivial, by simp, by simp⟩
  | [k], hsub, _ =>
    rw [normF_single]
    have hk := hsub k (by simp)
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hc := hcn _ hk
      simp only [CT.S] at hS; subst hS
      exact hc
    · simp only [conn_node, KidsConn]
      refine ⟨⟨hcn k hk, trivial⟩, ?_, by simp⟩
      intro k' hk'
      simp at hk'; subst hk'; exact h2 k' hk
  | a :: b :: t, hsub, h3' =>
    rw [normF_ge2, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [ConnL_iff]; intro k hk; rw [mem_sortKids] at hk; exact hcn k (hsub k hk)
    · intro k hk; rw [mem_sortKids] at hk; exact h2 k (hsub k hk)
    · exact ((sortKids_perm S _).pairwise_iff (fun {x y} hxy v hvy hvx => hxy v hvx hvy)).2 h3'

mutual
theorem conn_norm_rec : ∀ q : CT, Conn q → Conn (norm q)
  | node S y ks, h => by
    rw [norm_node']
    apply conn_normF h
    rw [← normL_eq_map]
    exact connL_normL_rec ks h.1
theorem connL_normL_rec : ∀ ks : List CT, ConnL ks → ConnL (normL ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_norm_rec k h.1, connL_normL_rec ks h.2⟩
end

theorem conn_norm_pair : (type_of% @conn_norm_rec) ∧ (type_of% @connL_normL_rec) :=
  ⟨@conn_norm_rec, @connL_normL_rec⟩

theorem conn_norm : type_of% @conn_norm_rec := conn_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule25

-- Lax689794Proofs.Chars.NormConfl
section SourceModule26

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## sequence facts -/

theorem head_push (t : List ℕ) (x y : ℕ) : (push (x :: t) y).head? = some x := by
  unfold push cut
  by_cases h : ∀ z ∈ t, InR z x y
  · rw [if_pos h]
    by_cases h2 : t = [] ∧ x = y
    · rw [if_pos h2]; simp [h2.2]
    · rw [if_neg h2]; simp
  · rw [if_neg h]; simp

theorem head_foldl_push (z : List ℕ) : ∀ (t : List ℕ) (x : ℕ), t.head? = some x → (z.foldl push t).head? = some x := by
  induction z with
  | nil => intro t x h; exact h
  | cons a z ih =>
    intro t x h
    cases t with
    | nil => simp at h
    | cons x' t' =>
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      exact ih _ _ (head_push t' x' a)

theorem head_typical_cons (a : ℕ) (l : List ℕ) : (typical (a :: l)).head? = some a := by
  have : typical (a :: l) = l.foldl push [a] := by
    simp [typical, push_nil]
  rw [this]
  exact head_foldl_push l [a] a rfl

theorem take_one_of_head {l : List ℕ} {a : ℕ} (h : l.head? = some a) : l.take 1 = [a] := by
  cases l with
  | nil => simp at h
  | cons b l => simp at h; simp [h]

/-- The first entry of a concatenation's typical sequence is the first entry of the first part. -/
theorem typical_append_take_one {y : List ℕ} (hy : y ≠ []) (z : List ℕ) :
    (typical (y ++ z)).take 1 = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l =>
    rw [List.cons_append, take_one_of_head (head_typical_cons a (l ++ z))]
    simp

/-! ## non-empty sequences -/

mutual
/-- All run sequences are non-empty. -/
def YNe : CT → Prop
  | node S y ks => y ≠ [] ∧ YNeL ks
def YNeL : List CT → Prop
  | [] => True
  | k :: ks => YNe k ∧ YNeL ks
end

/-! ## the relabelling -/

/-- Forget the vertex `x` from every label. -/
abbrev rl (x : ℕ) : CT → CT := relabel (fun S => S.erase x)

theorem rl_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    rl x (node S y ks) = node (S.erase x) y (ks.map (rl x)) := relabel_node _ _ _ _

/-- `norm ∘ rl x`. -/
def g (x : ℕ) (n : CT) : CT := norm (rl x n)

theorem norm_rl_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (F : List CT) :
    norm (rl x (node S y F)) = normF (S.erase x) y ((F.map (g x)).filter (keep (S.erase x))) := by
  rw [rl_node, norm_node', List.map_map]; rfl

/-- A pruned kid stays pruned. -/
theorem keep_g_false (x : ℕ) {S : Finset ℕ} {n : CT} (h : keep S n = false) :
    keep (S.erase x) (g x n) = false := by
  obtain ⟨h1, h2⟩ := keep_eq_false_iff.1 h
  obtain ⟨Sn, yn, kn⟩ := n
  simp only [CT.kids, CT.S] at h1 h2; subst h1
  unfold g
  rw [rl_node, norm_node']
  simp only [List.map_nil, List.filter_nil, normF_nil]
  rw [keep_eq_false_iff]
  exact ⟨rfl, Finset.erase_subset_erase x h2⟩

theorem filter_g (x : ℕ) (S : Finset ℕ) (K : List CT) :
    (K.map (g x)).filter (keep (S.erase x)) = ((K.filter (keep S)).map (g x)).filter (keep (S.erase x)) := by
  induction K with
  | nil => rfl
  | cons n K ih =>
    by_cases hn : keep S n = true
    · simp [List.filter_cons, hn, ih]
    · have hn' : keep S n = false := by simpa using hn
      have := keep_g_false x hn'
      simp [List.filter_cons, hn', this, ih]

/-- A permutation of the (filtered) kids with distinct keys does not change the normal form. -/
theorem normF_perm {S : Finset ℕ} {y : List ℕ} {L1 L2 : List CT} (hp : L1.Perm L2)
    (hd : L2.Pairwise (fun a b => key S a ≠ key S b)) : normF S y L1 = normF S y L2 := by
  match L1, L2, hp, hd with
  | [], [], _, _ => rfl
  | [], _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _ => exact absurd hp.length_eq (by simp)
  | [a], [b], hp, _ =>
    have : a = b := by simpa using hp.eq_singleton
    subst this; rfl
  | [a], _ :: _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _ :: _, [b], hp, _ => exact absurd hp.length_eq (by simp)
  | a :: b :: t, c :: d :: u, hp, hd =>
    rw [normF_ge2, normF_ge2]
    congr 1
    haveI : Std.Symm (fun a b : CT => key S a ≠ key S b) := ⟨fun a b h => Ne.symm h⟩
    apply List.Perm.eq_of_pairwise (le := fun a b => key S a ≤ key S b)
    · intro a b ha hb h1 h2
      have ha' : a ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 ha |> hp.mem_iff.1
      have hb' : b ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 hb
      by_contra hne
      exact hd.forall ha' hb' hne (le_antisymm h1 h2)
    · exact sortKids_pairwise _ _
    · exact sortKids_pairwise _ _
    · exact ((sortKids_perm S _).trans hp).trans (sortKids_perm S _).symm

theorem g_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (F : List CT) :
    g x (node S y F) = normF (S.erase x) y ((F.map (g x)).filter (keep (S.erase x))) := norm_rl_node x S y F

theorem keep_normF_nil (S : Finset ℕ) (y : List ℕ) : keep S (normF S y []) = false := by
  rw [keep_eq_false_iff]; exact ⟨rfl, subset_rfl⟩

theorem keep_normF_ne {S : Finset ℕ} {y : List ℕ} {N : List CT} (hN : N ≠ []) (hk : ∀ n ∈ N, keep S n = true) :
    keep S (normF S y N) = true := by
  rw [keep_eq_true_iff]
  match N, hN, hk with
  | [k'], _, hk =>
    rw [normF_single]
    have hk' := keep_eq_true_iff.1 (hk k' (by simp))
    split_ifs with hS
    · intro ⟨h1, h2⟩
      exact hk' ⟨h1, by rw [hS]⟩
    · intro ⟨h1, _⟩; exact absurd h1 (by simp [CT.kids])
  | a :: b :: t, _, hk =>
    rw [normF_ge2]
    intro ⟨h1, _⟩
    exact sortKids_ne_nil (by simp) h1

theorem take_take_one (y : List ℕ) : (y.take 1).take 1 = y.take 1 := by simp [List.take_take]

theorem typ_assoc_l (a b c : List ℕ) : typical (typical (a ++ b) ++ c) = typical (a ++ b ++ c) :=
  (typical_append_typical_left (a ++ b) c).symm

theorem typ_assoc_r (a b c : List ℕ) : typical (a ++ typical (b ++ c)) = typical (a ++ (b ++ c)) :=
  (typical_append_typical_right a (b ++ c)).symm

/-- The one-step invariance, at a node. -/
theorem nrn_step (x : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) (hy : y ≠ [])
    (hd : ((ks.map (g x)).filter (keep (S.erase x))).Pairwise
      (fun a b => key (S.erase x) a ≠ key (S.erase x) b))
    (IH : ∀ k ∈ ks, g x (norm k) = g x k) :
    norm (rl x (norm (node S y ks))) = norm (rl x (node S y ks)) := by
  have hK : ks.map (g x) = (ks.map norm).map (g x) := by
    rw [List.map_map]; apply List.map_congr_left; intro k hk; exact (IH k hk).symm
  rw [hK, filter_g x S (ks.map norm)] at hd
  rw [norm_node', norm_rl_node, hK, filter_g x S (ks.map norm)]
  generalize (ks.map norm).filter (keep S) = F0 at hd ⊢
  match F0, hd with
  | [], _ =>
    simp [normF_nil, norm_rl_node, take_take_one]
  | [k], _ =>
    obtain ⟨Sk, yk, kk⟩ := k
    rw [normF_single]
    by_cases hS : (node Sk yk kk).S = S
    · rw [if_pos hS]
      simp only [CT.S] at hS; subst hS
      simp only [CT.kids, CT.y]
      rw [norm_rl_node]
      simp only [List.map_cons, List.map_nil]
      rw [g_node]
      generalize hN : (kk.map (g x)).filter (keep (Sk.erase x)) = N
      have hkeep : ∀ n ∈ N, keep (Sk.erase x) n = true := by
        intro n hn; rw [← hN] at hn; exact (List.mem_filter.1 hn).2
      match N, hN, hkeep with
      | [], hN, _ =>
        rw [List.filter_cons_of_neg (by rw [keep_normF_nil]; simp), List.filter_nil, normF_nil, normF_nil,
          typical_append_take_one hy]
      | [k'], hN, hkeep =>
        have hM : keep (Sk.erase x) (normF (Sk.erase x) yk [k']) = true :=
          keep_normF_ne (by simp) hkeep
        rw [List.filter_cons_of_pos hM, List.filter_nil, normF_single (Sk.erase x) y, normF_S, if_pos rfl,
          normF_single (Sk.erase x) yk k', normF_single (Sk.erase x) _ k']
        by_cases hk' : k'.S = Sk.erase x
        · simp only [if_pos hk', CT.y, CT.kids]
          rw [typ_assoc_l, typ_assoc_r, List.append_assoc]
        · simp only [if_neg hk', CT.y, CT.kids]
      | a :: b :: t, hN, hkeep =>
        have hM : keep (Sk.erase x) (normF (Sk.erase x) yk (a :: b :: t)) = true :=
          keep_normF_ne (by simp) hkeep
        rw [List.filter_cons_of_pos hM, List.filter_nil, normF_single (Sk.erase x) y, normF_S, if_pos rfl,
          normF_ge2, normF_ge2]
        rfl
    · rw [if_neg hS, norm_rl_node]
  | a :: b :: t, hd =>
    rw [normF_ge2, norm_rl_node]
    apply normF_perm _ hd
    exact ((List.Perm.map _ (sortKids_perm S _)).filter _)

mutual
theorem g_norm_rec (x : ℕ) : ∀ q : CT, Conn q → YNe q → g x (norm q) = g x q
  | node S y ks, hc, hy => by
    have IH := g_normL_rec x ks hc.1 hy.2
    have hk : KidsConn (S.erase x) (ks.map (rl x)) := by
      have := conn_relabel_erase x _ hc
      rw [relabel_node, conn_node] at this
      exact this
    have hd : ((ks.map (g x)).filter (keep (S.erase x))).Pairwise
        (fun a b => key (S.erase x) a ≠ key (S.erase x) b) := by
      have := survivors_keys_distinct hk
      rw [List.map_map] at this
      exact this
    exact nrn_step x S y ks hy.1 hd IH
theorem g_normL_rec (x : ℕ) : ∀ ks : List CT, ConnL ks → YNeL ks → ∀ k ∈ ks, g x (norm k) = g x k
  | [], _, _, k, hk => by simp at hk
  | k' :: ks, hc, hy, k, hk => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e]; exact g_norm_rec x k' hc.1 hy.1
    · exact g_normL_rec x ks hc.2 hy.2 k hk
end

theorem g_norm_pair : (type_of% @g_norm_rec) ∧ (type_of% @g_normL_rec) :=
  ⟨@g_norm_rec, @g_normL_rec⟩

theorem g_norm : type_of% @g_norm_rec := g_norm_pair.1

/-- **Confluence of the normal form** under forgetting a vertex (repaired statement: `f = erase x`, `p` connected with
non-empty sequences; see the module docstring). -/
theorem norm_relabel_norm (x : ℕ) {p : CT} (hc : Conn p) (hy : YNe p) :
    norm (relabel (fun S => S.erase x) (norm p)) = norm (relabel (fun S => S.erase x) p) :=
  g_norm x p hc hy

end CT

end Lax689794Proofs.Chars

end SourceModule26

-- Lax689794Proofs.Chars.NormMono
section SourceModule27

/-!
# `norm` and `relabel` are monotone for `DomC` (work package C1)

`norm_mono : DomC a b → DomC (norm a) (norm b)` — the pruning and the sorting depend on the labels (shared by
`DomC`-related trees), and the sequences are only concatenated, cut to their first entry and made typical
(Lemmas 3.19 and 3.11).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## sequence facts -/

theorem dom_take_one {a b : List ℕ} (h : Dom a b) : Dom (a.take 1) (b.take 1) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  cases a with
  | nil =>
    rw [ext_nil_iff] at ha; subst ha
    have : b' = [] := by simpa using hle
    subst this
    rw [ext_nil_right] at hb; subst hb
    exact Dom.refl _
  | cons x a0 =>
    cases b with
    | nil =>
      rw [ext_nil_iff] at hb; subst hb
      have : a' = [] := by simpa using hle
      subst this; exact absurd ha (by simp)
    | cons z b0 =>
      obtain ⟨p, u, rfl, -⟩ := ext_cons_iff.1 ha
      obtain ⟨q, v, rfl, -⟩ := ext_cons_iff.1 hb
      simp only [List.replicate_succ, List.cons_append] at hle
      cases hle with
      | cons hxz _ =>
        exact ⟨[x], [z], by simpa using Ext.refl [x], by simpa using Ext.refl [z],
          List.Forall₂.cons hxz List.Forall₂.nil⟩

namespace CT

/-! ## `DomCL` as `Forall₂` -/

theorem domCL_iff {a b : List CT} : DomCL a b ↔ List.Forall₂ DomC a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [DomCL]
  | cons k ks ih =>
    cases b with
    | nil => simp [DomCL]
    | cons k' ks' => simp [DomCL, ih]

mutual
theorem domC_verts_rec : ∀ {a b : CT}, DomC a b → verts a = verts b
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, -, hk⟩ := h
    simp only [verts_node]; rw [domCL_vertsL_rec hk]
theorem domCL_vertsL_rec : ∀ {a b : List CT}, DomCL a b → vertsL a = vertsL b
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [vertsL]; rw [domC_verts_rec h.1, domCL_vertsL_rec h.2]
end

theorem domC_verts_pair : (type_of% @domC_verts_rec) ∧ (type_of% @domCL_vertsL_rec) :=
  ⟨@domC_verts_rec, @domCL_vertsL_rec⟩

theorem domC_verts : type_of% @domC_verts_rec := domC_verts_pair.1

theorem domC_S {a b : CT} (h : DomC a b) : a.S = b.S := by
  cases a; cases b; exact h.1

theorem domC_kids_nil {a b : CT} (h : DomC a b) : a.kids = [] ↔ b.kids = [] := by
  cases a with
  | node S y ks =>
    cases b with
    | node S' y' ks' =>
      have hk := domCL_iff.1 h.2.2
      simp only [CT.kids]
      exact ⟨fun e => by subst e; simpa using hk, fun e => by subst e; simpa using hk.length_eq⟩

theorem domC_keep (S : Finset ℕ) {a b : CT} (h : DomC a b) : keep S a = keep S b := by
  have h1 := domC_S h
  have h2 := domC_kids_nil h
  unfold keep isLeaf
  have : (a.kids.isEmpty) = (b.kids.isEmpty) := by
    rw [Bool.eq_iff_iff]; simp [h2]
  rw [this, h1]

theorem domC_key (S : Finset ℕ) {a b : CT} (h : DomC a b) : key S a = key S b := by
  unfold key; rw [domC_verts h]

theorem domCL_filter (S : Finset ℕ) {K K' : List CT} (h : DomCL K K') :
    DomCL (K.filter (keep S)) (K'.filter (keep S)) := by
  rw [domCL_iff] at h ⊢
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l l' hab _ ih =>
    rw [List.filter_cons, List.filter_cons, domC_keep S hab]
    split_ifs
    · exact List.Forall₂.cons hab ih
    · exact ih

theorem domCL_sortKids (S : Finset ℕ) {F F' : List CT} (h : DomCL F F') :
    DomCL (sortKids S F) (sortKids S F') := by
  rw [domCL_iff] at h ⊢
  set l := F.zip F' with hl
  have hF : F = l.map Prod.fst := by
    rw [hl, List.map_fst_zip h.length_eq.le]
  have hF' : F' = l.map Prod.snd := by
    rw [hl, List.map_snd_zip h.length_eq.ge]
  have hmem : ∀ p ∈ l, DomC p.1 p.2 := by
    intro ⟨a, b⟩ hp
    rw [hl] at hp
    exact (List.forall₂_iff_zip.1 h).2 hp
  set r : CT × CT → CT × CT → Bool := fun p q => decide (key S p.1 ≤ key S q.1) with hr
  have h1 : (l.mergeSort r).map Prod.fst = sortKids S F := by
    rw [hF]; unfold sortKids
    exact List.map_mergeSort (fun a _ b _ => rfl)
  have h2 : (l.mergeSort r).map Prod.snd = sortKids S F' := by
    rw [hF']; unfold sortKids
    apply List.map_mergeSort
    intro a ha b hb
    simp only [hr]
    rw [domC_key S (hmem a ha), domC_key S (hmem b hb)]
  rw [← h1, ← h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro p hp
  exact hmem p ((List.mem_mergeSort).1 hp)

theorem normF_mono {S : Finset ℕ} {y y' : List ℕ} (hy : Dom y y') :
    ∀ {F F' : List CT}, DomCL F F' → DomC (normF S y F) (normF S y' F')
  | [], [], _ => ⟨rfl, dom_take_one hy, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | [k], [k'], h => by
    rw [normF_single, normF_single]
    have hS := domC_S h.1
    by_cases hk : k.S = S
    · rw [if_pos hk, if_pos (hS ▸ hk)]
      cases k; cases k'
      obtain ⟨-, hyk, hkids⟩ := h.1
      exact ⟨rfl, dom_typical_iff.1 (Dom.append hy hyk), hkids⟩
    · rw [if_neg hk, if_neg (hS ▸ hk)]
      exact ⟨rfl, hy, h.1, trivial⟩
  | [k], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [k'], h => h.2.elim
  | a :: b :: t, a' :: b' :: t', h => by
    rw [normF_ge2, normF_ge2]
    exact ⟨rfl, hy, domCL_sortKids S h⟩

mutual
theorem norm_mono_rec : ∀ {a b : CT}, DomC a b → DomC (norm a) (norm b)
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    rw [norm_node', norm_node']
    apply normF_mono hy
    apply domCL_filter
    have := normL_mono_rec hk
    rwa [normL_eq_map, normL_eq_map] at this
theorem normL_mono_rec : ∀ {a b : List CT}, DomCL a b → DomCL (normL a) (normL b)
  | [], [], _ => trivial
  | k :: ks, k' :: ks', h => ⟨norm_mono_rec h.1, normL_mono_rec h.2⟩
end

theorem norm_mono_pair : (type_of% @norm_mono_rec) ∧ (type_of% @normL_mono_rec) :=
  ⟨@norm_mono_rec, @normL_mono_rec⟩

theorem norm_mono : type_of% @norm_mono_rec := norm_mono_pair.1

mutual
theorem relabel_mono_rec (f : Finset ℕ → Finset ℕ) : ∀ {a b : CT}, DomC a b → DomC (relabel f a) (relabel f b)
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    exact ⟨rfl, hy, relabelL_mono_rec f hk⟩
theorem relabelL_mono_rec (f : Finset ℕ → Finset ℕ) : ∀ {a b : List CT}, DomCL a b → DomCL (relabelL f a) (relabelL f b)
  | [], [], _ => trivial
  | k :: ks, k' :: ks', h => ⟨relabel_mono_rec f h.1, relabelL_mono_rec f h.2⟩
end

theorem relabel_mono_pair : (type_of% @relabel_mono_rec) ∧ (type_of% @relabelL_mono_rec) :=
  ⟨@relabel_mono_rec, @relabelL_mono_rec⟩

theorem relabel_mono : type_of% @relabel_mono_rec := relabel_mono_pair.1

/-- **`forgetC` is monotone** for `DomC`. -/
theorem forgetC_mono (x : ℕ) {a b : CT} (h : DomC a b) : DomC (forgetC x a) (forgetC x b) :=
  norm_mono (relabel_mono _ h)

end CT

end Lax689794Proofs.Chars

end SourceModule27

-- Lax689794Proofs.Chars.NormGood
section SourceModule28

/-!
# `norm` produces well-formed characteristics (work package C1)

`good_norm : Loc B q → Conn q → Good B (norm q)` — `Loc` is the local part of `Good` that survives relabelling
(labels in `B`, typical non-empty sequences at least `|S|`); the remaining clauses of `Good` (no prunable leaf kid,
single kids change label, strict key order, leaf runs have one entry) are *produced* by `norm`.
`maxEntry_norm_le : maxEntry (norm q) ≤ maxEntry q`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

mutual
/-- The local shape invariants of `Good` that do not mention the kids' order or pruning. -/
def Loc (B : Finset ℕ) : CT → Prop
  | node S y ks => S ⊆ B ∧ typical y = y ∧ y ≠ [] ∧ (∀ e ∈ y, S.card ≤ e) ∧ LocL B ks
def LocL (B : Finset ℕ) : List CT → Prop
  | [] => True
  | k :: ks => Loc B k ∧ LocL B ks
end

theorem LocL_iff {B : Finset ℕ} {ks : List CT} : LocL B ks ↔ ∀ k ∈ ks, Loc B k := by
  induction ks with
  | nil => simp [LocL]
  | cons k ks ih => simp [LocL, ih]

theorem GoodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

mutual
theorem loc_of_good_rec {B : Finset ℕ} : ∀ q : CT, Good B q → Loc B q
  | node S y ks, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, locL_of_goodL_rec ks h.2.2.2.2.2.2.2.2⟩
theorem locL_of_goodL_rec {B : Finset ℕ} : ∀ ks : List CT, GoodL B ks → LocL B ks
  | [], _ => trivial
  | k :: ks, h => ⟨loc_of_good_rec k h.1, locL_of_goodL_rec ks h.2⟩
end

theorem loc_of_good_pair : (type_of% @loc_of_good_rec) ∧ (type_of% @locL_of_goodL_rec) :=
  ⟨@loc_of_good_rec, @locL_of_goodL_rec⟩

theorem loc_of_good : type_of% @loc_of_good_rec := loc_of_good_pair.1

mutual
theorem loc_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ q : CT, Loc B q → Loc (B.erase x) (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    refine ⟨Finset.erase_subset_erase x h.1, h.2.1, h.2.2.1, fun e he => ?_, ?_⟩
    · exact (Finset.card_erase_le).trans (h.2.2.2.1 e he)
    · exact locL_relabel_erase_rec x ks h.2.2.2.2
theorem locL_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ ks : List CT, LocL B ks →
    LocL (B.erase x) (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨loc_relabel_erase_rec x k h.1, locL_relabel_erase_rec x ks h.2⟩
end

theorem loc_relabel_erase_pair : (type_of% @loc_relabel_erase_rec) ∧ (type_of% @locL_relabel_erase_rec) :=
  ⟨@loc_relabel_erase_rec, @locL_relabel_erase_rec⟩

theorem loc_relabel_erase : type_of% @loc_relabel_erase_rec := loc_relabel_erase_pair.1

/-- The cut-down sequence of a run is typical. -/
theorem typical_take_one {y : List ℕ} (hy : y ≠ []) : typical (y.take 1) = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l => simpa using typical_singleton a

theorem good_normF {B S : Finset ℕ} {y : List ℕ} {F : List CT} (hS : S ⊆ B) (hyt : typical y = y) (hyne : y ≠ [])
    (hge : ∀ e ∈ y, S.card ≤ e) (hF : ∀ n ∈ F, Good B n ∧ ¬ (n.kids = [] ∧ n.S ⊆ S))
    (hd : F.Pairwise (fun a b => key S a ≠ key S b)) : Good B (normF S y F) := by
  match F, hF, hd with
  | [], _, _ =>
    rw [normF_nil]
    refine ⟨hS, typical_take_one hyne, ?_, ?_, fun _ => ?_, by simp, by simp, by simp, trivial⟩
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
    · intro e he; exact hge e (List.mem_of_mem_take he)
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
  | [k], hF, _ =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hF k (by simp)
    split_ifs with hkS
    · obtain ⟨Sk, yk, kk⟩ := k
      simp only [CT.S] at hkS; subst hkS
      simp only [Good] at hk
      obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9⟩ := hk
      simp only [CT.kids] at hkp
      have hkk : kk ≠ [] := fun e => hkp ⟨e, subset_rfl⟩
      refine ⟨hS, typical_typical _, typical_ne_nil (by simp [hyne]), ?_, fun e => absurd e hkk, hk6, hk7, hk8, hk9⟩
      intro e he
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hge e h
      · exact hk4 e h
    · refine ⟨hS, hyt, hyne, hge, fun e => by simp at e, ?_, ?_, by simp, ⟨hk, trivial⟩⟩
      · intro j hj hjk; simp at hj; subst hj; exact fun h => hkp ⟨hjk, h⟩
      · intro j hj; have : k = j := by simpa using hj
        subst this; exact hkS
  | a :: b :: t, hF, hd =>
    rw [normF_ge2]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨hS, hyt, hyne, hge, fun e => absurd e hne, ?_, ?_, sortKids_strict hd, ?_⟩
    · intro k hk hkk; rw [mem_sortKids] at hk; exact fun h => (hF k hk).2 ⟨hkk, h⟩
    · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
    · rw [GoodL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hF k hk).1

mutual
theorem good_norm_rec {B : Finset ℕ} : ∀ q : CT, Loc B q → Conn q → Good B (norm q)
  | node S y ks, h, hc => by
    rw [norm_node']
    apply good_normF h.1 h.2.1 h.2.2.1 h.2.2.2.1
    · intro n hn
      obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
      refine ⟨?_, keep_eq_true_iff.1 hn2⟩
      have := goodL_normL_rec ks h.2.2.2.2 hc.1
      rw [normL_eq_map, GoodL_iff] at this
      exact this n hn1
    · exact survivors_keys_distinct hc
theorem goodL_normL_rec {B : Finset ℕ} : ∀ ks : List CT, LocL B ks → ConnL ks → GoodL B (normL ks)
  | [], _, _ => trivial
  | k :: ks, h, hc => ⟨good_norm_rec k h.1 hc.1, goodL_normL_rec ks h.2 hc.2⟩
end

theorem good_norm_pair : (type_of% @good_norm_rec) ∧ (type_of% @goodL_normL_rec) :=
  ⟨@good_norm_rec, @goodL_normL_rec⟩

theorem good_norm : type_of% @good_norm_rec := good_norm_pair.1

/-! ## the largest entry -/

theorem foldr_max_le_iff {l : List ℕ} {n : ℕ} : l.foldr max 0 ≤ n ↔ ∀ e ∈ l, e ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem maxEntryL_le_iff {ks : List CT} {n : ℕ} :
    maxEntryL ks ≤ n ↔ ∀ k ∈ ks, maxEntry k ≤ n := by
  induction ks with
  | nil => simp [maxEntryL]
  | cons k ks ih => simp [maxEntryL, ih]

theorem maxEntry_le_iff {S : Finset ℕ} {y : List ℕ} {ks : List CT} {n : ℕ} :
    maxEntry (node S y ks) ≤ n ↔ (∀ e ∈ y, e ≤ n) ∧ ∀ k ∈ ks, maxEntry k ≤ n := by
  rw [maxEntry, max_le_iff, foldr_max_le_iff, maxEntryL_le_iff]

theorem maxEntry_normF_le {S : Finset ℕ} {y : List ℕ} {K : List CT} {n : ℕ}
    (hy : ∀ e ∈ y, e ≤ n) (hK : ∀ k ∈ K, maxEntry k ≤ n) : maxEntry (normF S y (K.filter (keep S))) ≤ n := by
  have hF : ∀ k ∈ K.filter (keep S), maxEntry k ≤ n := fun k hk => hK k (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hF
  match F, hF with
  | [], _ =>
    rw [normF_nil, maxEntry_le_iff]
    exact ⟨fun e he => hy e (List.mem_of_mem_take he), by simp⟩
  | [k], hF =>
    rw [normF_single]
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hk := maxEntry_le_iff.1 (hF (node Sk yk kk) (by simp))
      rw [maxEntry_le_iff]
      refine ⟨fun e he => ?_, hk.2⟩
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hy e h
      · exact hk.1 e h
    · rw [maxEntry_le_iff]
      refine ⟨hy, fun j hj => ?_⟩
      simp at hj; subst hj; exact hF _ (by simp)
  | a :: b :: t, hF =>
    rw [normF_ge2, maxEntry_le_iff]
    exact ⟨hy, fun k hk => hF k (mem_sortKids.1 hk)⟩

mutual
theorem maxEntry_norm_le_rec : ∀ q : CT, maxEntry (norm q) ≤ maxEntry q
  | node S y ks => by
    have h := (maxEntry_le_iff (n := maxEntry (node S y ks))).1 le_rfl
    have hL := maxEntryL_norm_le_rec ks
    rw [norm_node']
    apply maxEntry_normF_le h.1
    intro k hk
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
    exact (maxEntry_norm_le_mem_rec ks k0 hk0).trans (h.2 k0 hk0)
theorem maxEntryL_norm_le_rec : ∀ ks : List CT, maxEntryL (normL ks) ≤ maxEntryL ks
  | [] => le_rfl
  | k :: ks => by
    simp only [normL, maxEntryL]
    exact max_le_max (maxEntry_norm_le_rec k) (maxEntryL_norm_le_rec ks)
theorem maxEntry_norm_le_mem_rec : ∀ (ks : List CT), ∀ k ∈ ks, maxEntry (norm k) ≤ maxEntry k
  | [], k, hk => by simp at hk
  | k' :: ks, k, hk => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e]; exact maxEntry_norm_le_rec k'
    · exact maxEntry_norm_le_mem_rec ks k hk
end

theorem maxEntry_norm_le_triple : (type_of% @maxEntry_norm_le_rec) ∧ (type_of% @maxEntryL_norm_le_rec) ∧ (type_of% @maxEntry_norm_le_mem_rec) :=
  ⟨@maxEntry_norm_le_rec, @maxEntryL_norm_le_rec, @maxEntry_norm_le_mem_rec⟩

theorem maxEntry_norm_le : type_of% @maxEntry_norm_le_rec := maxEntry_norm_le_triple.1

mutual
theorem maxEntry_relabel_rec (f : Finset ℕ → Finset ℕ) : ∀ q : CT, maxEntry (relabel f q) = maxEntry q
  | node S y ks => by simp only [relabel, maxEntry, maxEntryL_relabelL_rec f ks]
theorem maxEntryL_relabelL_rec (f : Finset ℕ → Finset ℕ) : ∀ ks : List CT, maxEntryL (relabelL f ks) = maxEntryL ks
  | [] => rfl
  | k :: ks => by simp only [relabelL, maxEntryL, maxEntry_relabel_rec f k, maxEntryL_relabelL_rec f ks]
end

theorem maxEntry_relabel_pair : (type_of% @maxEntry_relabel_rec) ∧ (type_of% @maxEntryL_relabelL_rec) :=
  ⟨@maxEntry_relabel_rec, @maxEntryL_relabelL_rec⟩

theorem maxEntry_relabel : type_of% @maxEntry_relabel_rec := maxEntry_relabel_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule28

-- Lax689794Proofs.Chars.IntroChains
section SourceModule29

/-!
# `allChains` enumerates exactly the nested chains (work package C4, part 1)

`mem_allChains`: `(chain, M) ∈ allChains S N` iff `chain` is a strictly decreasing sequence of subsets of `S`
containing `N` and `M` is a superset of `N` inside the last chain element (inside `S` if the chain is empty).

The enumeration `chainsGo` is a fuelled recursion; `chainsGo_iff` characterises its outputs for arbitrary fuel,
`bound` and accumulated `chain`, and the fuel `|S| + 1` of `allChains` is then shown not to cut any chain (a strictly
decreasing chain of subsets of `S` has at most `|S| + 1` elements).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## the candidates -/

theorem sort_sublist_of_subset {A B : Finset ℕ} (h : A ⊆ B) :
    (A.sort (· ≤ ·)).Sublist (B.sort (· ≤ ·)) := by
  have hf : (B.sort (· ≤ ·)).filter (fun x => decide (x ∈ A)) = A.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ h1 h2; exact le_antisymm h1 h2
    · exact (Finset.pairwise_sort _ _).filter _
    · exact Finset.pairwise_sort _ _
    · rw [List.perm_ext_iff_of_nodup]
      · intro x
        simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
      · exact (Finset.sort_nodup _ _).filter _
      · exact Finset.sort_nodup _ _
  rw [← hf]; exact List.filter_sublist

/-- The candidates are exactly the sets between `N` and `N ∪ S`. -/
theorem mem_chainCands {S N X : Finset ℕ} : X ∈ chainCands S N ↔ N ⊆ X ∧ X ⊆ N ∪ S := by
  unfold chainCands
  rw [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [List.mem_sublists] at hc
    refine ⟨Finset.subset_union_left, Finset.union_subset Finset.subset_union_left ?_⟩
    intro x hx
    rw [List.mem_toFinset] at hx
    have := hc.subset hx
    rw [Finset.mem_sort, Finset.mem_sdiff] at this
    exact Finset.mem_union_right _ this.1
  · rintro ⟨h1, h2⟩
    refine ⟨(X \ N).sort (· ≤ ·), ?_, ?_⟩
    · rw [List.mem_sublists]
      apply sort_sublist_of_subset
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rcases Finset.mem_union.1 (h2 hx.1) with h | h
      · exact absurd h hx.2
      · exact h
    · rw [Finset.sort_toFinset]; exact Finset.union_sdiff_of_subset h1

/-! ## the recursion `chainsGo` -/

/-- The chain conditions of an extension `l` below the bound `b`; `s` says that the first element must be strictly
inside `b` (the accumulated chain is non-empty). -/
def ChainOK (b : Finset ℕ) (s : Bool) : List (Finset ℕ) → Prop
  | [] => True
  | X :: r => X ⊆ b ∧ (s = true → X ⊂ b) ∧ ChainOK X true r

theorem chainsGo_iff (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ))
    (c : List (Finset ℕ)) (M : Finset ℕ),
    (c, M) ∈ chainsGo cands fuel bound chain ↔
      ∃ ext, c = chain ++ ext ∧ ext.length ≤ fuel ∧ (∀ X ∈ ext, X ∈ cands) ∧
        ChainOK bound (!chain.isEmpty) ext ∧ M ∈ cands ∧ M ⊆ ext.getLastD bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain c M
    simp only [chainsGo, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨M', ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
    · rintro ⟨ext, rfl, hl, -, -, hM, hsub⟩
      have : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
  | succ fuel ih =>
    intro bound chain c M
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
      List.mem_flatMap, Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · rintro (⟨M', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨X, ⟨hX, ⟨hXb, hs⟩⟩, hm⟩)
      · exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
      · obtain ⟨ext', rfl, hl, hc, hok, hM, hsub⟩ := (ih X (chain ++ [X]) c M).1 hm
        have hne : (!(chain ++ [X]).isEmpty) = true := by simp
        rw [hne] at hok
        refine ⟨X :: ext', by simp, by simp; omega, ?_, ?_, hM, by rw [List.getLastD_cons]; exact hsub⟩
        · intro Y hY
          rcases List.mem_cons.1 hY with rfl | hY
          · exact hX
          · exact hc Y hY
        · refine ⟨hXb, ?_, hok⟩
          intro hs'
          rcases hs with h | h
          · simp [List.isEmpty_iff] at h hs'
            subst h; simp at hs'
          · exact h
    · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
      cases ext with
      | nil => exact Or.inl ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
      | cons X ext' =>
        right
        obtain ⟨hXb, hXs, hok'⟩ := hok
        refine ⟨X, ⟨hc X (by simp), hXb, ?_⟩, ?_⟩
        · by_cases hch : chain = []
          · left; simp [hch]
          · right; exact hXs (by simp [hch])
        · rw [ih X (chain ++ [X])]
          have hne : (!(chain ++ [X]).isEmpty) = true := by simp
          refine ⟨ext', by simp, by simp at hl; omega, fun Y hY => hc Y (by simp [hY]), ?_, hM, ?_⟩
          · rw [hne]; exact hok'
          · rw [List.getLastD_cons] at hsub; exact hsub

/-! ## chains are short -/

theorem chain_length_le {n : ℕ} : ∀ {l : List (Finset ℕ)}, l.IsChain (fun X Y => Y ⊂ X) →
    (∀ X ∈ l, X.card ≤ n) → l.length ≤ n + 1 := by
  intro l
  induction l generalizing n with
  | nil => intro _ _; simp
  | cons X r ih =>
    intro hc hn
    cases r with
    | nil => simp
    | cons Y r' =>
      rw [List.isChain_cons_cons] at hc
      have hXn := hn X (by simp)
      have hlt : Y.card < X.card := Finset.card_lt_card hc.1
      have := ih (n := n - 1) hc.2 (by
        intro Z hZ
        have hpw : (Y :: r').Pairwise (fun X Y => Y ⊂ X) := hc.2.pairwise
        rcases List.mem_cons.1 hZ with rfl | hZ'
        · omega
        · have := (List.pairwise_cons.1 hpw).1 Z hZ'
          have := Finset.card_lt_card this
          omega)
      simp only [List.length_cons] at this ⊢
      omega

theorem chainOK_of {N : Finset ℕ} : ∀ (l : List (Finset ℕ)) (b : Finset ℕ) (s : Bool),
    l.IsChain (fun X Y => Y ⊂ X) → (∀ X ∈ l.head?, X ⊆ b ∧ (s = true → X ⊂ b)) → ChainOK b s l := by
  intro l
  induction l with
  | nil => intro b s _ _; trivial
  | cons X r ih =>
    intro b s hc hh
    obtain ⟨h1, h2⟩ := hh X rfl
    refine ⟨h1, h2, ih X true (List.isChain_cons.1 hc).2 ?_⟩
    intro Y hY
    have := (List.isChain_cons.1 hc).1 Y hY
    exact ⟨this.subset, fun _ => this⟩

theorem chainOK_sub (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l → ∀ X ∈ l, X ⊆ b := by
  intro l
  induction l generalizing b s with
  | nil => intro _ X hX; simp at hX
  | cons Y r ih =>
    intro h X hX
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.1 hX with rfl | hX
    · exact h1
    · exact (ih Y true h3 X hX).trans h1

theorem chainOK_chain (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l →
    l.IsChain (fun X Y => Y ⊂ X) := by
  intro l
  induction l generalizing b s with
  | nil => intro _; exact List.IsChain.nil
  | cons X r ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    cases r with
    | nil => exact List.IsChain.singleton X
    | cons Y r' =>
      obtain ⟨h4, h5, h6⟩ := h3
      exact List.IsChain.cons_cons (h5 rfl) (ih X true ⟨h4, h5, h6⟩)

/-- **`allChains` enumerates exactly the chains described in its docstring.** -/
theorem mem_allChains {S N : Finset ℕ} {chain : List (Finset ℕ)} {M : Finset ℕ} :
    (chain, M) ∈ allChains S N ↔
      (∀ X ∈ chain, N ⊆ X ∧ X ⊆ S) ∧ chain.IsChain (fun X Y => Y ⊂ X) ∧ N ⊆ M ∧ M ⊆ chain.getLastD S := by
  unfold allChains
  rw [chainsGo_iff]
  constructor
  · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
    have hsubS := chainOK_sub S (!([] : List (Finset ℕ)).isEmpty) _ hok
    refine ⟨fun X hX => ⟨(mem_chainCands.1 (hc X hX)).1, hsubS X hX⟩, chainOK_chain _ _ _ hok,
      (mem_chainCands.1 hM).1, hsub⟩
  · rintro ⟨hX, hch, hNM, hM⟩
    refine ⟨chain, by simp, ?_, ?_, ?_, ?_, hM⟩
    · apply (chain_length_le (n := S.card) hch _).trans (le_refl _)
      intro X hX'
      exact Finset.card_le_card (hX X hX').2
    · intro X hX'
      exact mem_chainCands.2 ⟨(hX X hX').1, (hX X hX').2.trans Finset.subset_union_right⟩
    · apply chainOK_of (N := N) chain S _ hch
      intro X hXh
      have hmem : X ∈ chain := List.mem_of_mem_head? hXh
      exact ⟨(hX X hmem).2, fun h => by simp at h⟩
    · have hMS : M ⊆ S := by
        refine hM.trans ?_
        -- the last element (or `S`) lies inside `S`
        cases hl : chain.getLast? with
        | none =>
          have : chain = [] := List.getLast?_eq_none_iff.1 hl
          subst this; simp
        | some Z =>
          have hZ : Z ∈ chain := List.mem_of_getLast? hl
          rw [List.getLastD_eq_getLast?, hl]; exact (hX Z hZ).2
      exact mem_chainCands.2 ⟨hNM, hMS.trans Finset.subset_union_right⟩

end Lax689794Proofs.Chars

end SourceModule29

-- Lax689794Proofs.Seq.Transport
section SourceModule30

/-!
# Split transport (S1): the sequence-level heart of the introduce transition

`Dom` transports splits in both directions:

* `split_transport_up`: if `y ≺ a` and `a` is split (exactly, or by duplicating one entry), then `y`
  has a split (a `splits` pair of Def. 3.10) whose two parts dominate the two parts of `a`;
* `split_transport_down`: if `τ a ≺ y` and `(d₁, d₂)` is a split of `y`, then `a` has an exact split
  whose typical parts dominate `d₁, d₂`.

Both are corollaries of one *core lemma* (`dom_append_split`): if `s ≺ w₁ ++ w₂` (with `w₁, w₂ ≠ []`)
then `s` itself splits as `s₁, s₂` (`IsSplit`) with `s₁ ≺ w₁`, `s₂ ≺ w₂`.  The core lemma is the cut
of an extension of `s` at an arbitrary index (`ext_split_cases`), which either falls between two
blocks (an exact split) or inside a block (a split with one entry duplicated).

No typicality hypothesis is needed anywhere (the blueprint's `typical y = y` is redundant).
-/

namespace Lax689794Proofs.Seq

/-- `a₁, a₂` is a split of the *exact* sequence `a`: either `a = a₁ ++ a₂` with both parts non-empty
(a cut between two entries), or `a = p ++ x :: q`, `a₁ = p ++ [x]`, `a₂ = x :: q` (a cut *at* an
entry, which is duplicated).  Both parts are non-empty. -/
def IsSplit (a a₁ a₂ : List ℕ) : Prop :=
  (a₁ ≠ [] ∧ a₂ ≠ [] ∧ a = a₁ ++ a₂) ∨ ∃ p x q, a = p ++ x :: q ∧ a₁ = p ++ [x] ∧ a₂ = x :: q

/-! ### Cutting an extension at an arbitrary index -/

theorem ext_append_split {w₁ w₂ v : List ℕ} (h : Ext (w₁ ++ w₂) v) :
    ∃ v₁ v₂, v = v₁ ++ v₂ ∧ Ext w₁ v₁ ∧ Ext w₂ v₂ := by
  obtain ⟨a1, a2, rfl, h1, h2⟩ := ext_cut w₁.length h
  rw [List.take_left' rfl] at h1
  rw [List.drop_left' rfl] at h2
  exact ⟨a1, a2, rfl, h1, h2⟩

theorem ext_dup (p q : List ℕ) (x : ℕ) : Ext (p ++ x :: q) ((p ++ [x]) ++ x :: q) := by
  have h : Ext (x :: q) (x :: x :: q) :=
    ext_cons_iff.mpr ⟨1, q, by simp [List.replicate_succ], Ext.refl q⟩
  have := Ext.append (Ext.refl p) h
  simpa using this

theorem ext_single_replicate {x m : ℕ} (hm : 1 ≤ m) : Ext [x] (List.replicate m x) := by
  simpa using ext_replicate (x := x) (p := 1) (q := m) le_rfl hm

/-- **Cut of an extension.**  An extension of `t` that is written `w₁ ++ w₂` (both non-empty) comes
from a cut of `t` between two entries, or at one entry (which is then shared). -/
theorem ext_split_cases : ∀ {t w₁ w₂ : List ℕ}, Ext t (w₁ ++ w₂) → w₁ ≠ [] → w₂ ≠ [] →
    (∃ t₁ t₂, t = t₁ ++ t₂ ∧ Ext t₁ w₁ ∧ Ext t₂ w₂) ∨
    (∃ p z q, t = p ++ z :: q ∧ Ext (p ++ [z]) w₁ ∧ Ext (z :: q) w₂) := by
  intro t
  induction t with
  | nil =>
    intro w₁ w₂ h h1 _
    rw [ext_nil_iff] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 h1
  | cons x t ih =>
    intro w₁ w₂ h h1 h2
    obtain ⟨p, u, hw, hu⟩ := ext_cons_iff.mp h
    rcases List.append_eq_append_iff.mp hw with ⟨a', hrep, hw2⟩ | ⟨c', hw1, hu'⟩
    · -- the cut falls inside the first block of `x`
      obtain ⟨hlen, hw1, ha'⟩ := List.replicate_eq_append_iff.mp hrep
      by_cases ha0 : a' = []
      · subst ha0
        left
        refine ⟨[x], t, rfl, ?_, by simpa using (hw2 ▸ hu)⟩
        rw [hw1]
        exact ext_single_replicate (by
          have : w₁.length ≠ 0 := by simpa using h1
          omega)
      · right
        refine ⟨[], x, t, rfl, ?_, ?_⟩
        · rw [hw1]
          simp only [List.nil_append]
          exact ext_single_replicate (by
            have : w₁.length ≠ 0 := by simpa using h1
            omega)
        · refine ext_cons_iff.mpr ⟨a'.length - 1, u, ?_, hu⟩
          have : a'.length ≠ 0 := by simpa using ha0
          rw [hw2, ha']
          have hh : a'.length - 1 + 1 = a'.length := by omega
          simp [hh]
    · -- the cut falls after the first block of `x`
      by_cases hc0 : c' = []
      · subst hc0
        left
        rw [hu', List.nil_append] at hu
        refine ⟨[x], t, rfl, ?_, hu⟩
        rw [hw1]
        simpa using ext_single_replicate (x := x) (m := p + 1) (by omega)
      · rw [hu'] at hu
        rcases ih hu hc0 h2 with ⟨t₁, t₂, rfl, e1, e2⟩ | ⟨p', z, q, rfl, e1, e2⟩
        · left
          exact ⟨x :: t₁, t₂, rfl, ext_cons_iff.mpr ⟨p, c', hw1, e1⟩, e2⟩
        · right
          refine ⟨x :: p', z, q, rfl, ?_, e2⟩
          exact ext_cons_iff.mpr ⟨p, c', hw1, e1⟩

theorem ne_nil_of_ext {u w : List ℕ} (h : Ext u w) (hw : w ≠ []) : u ≠ [] := by
  rintro rfl
  exact hw (ext_nil_iff.mp h)

/-! ### The core lemma -/

/-- **Core.**  If `s ≺ w₁ ++ w₂` with `w₁, w₂` non-empty, then `s` splits into `s₁, s₂` with
`s₁ ≺ w₁` and `s₂ ≺ w₂`. -/
theorem dom_append_split {s w₁ w₂ : List ℕ} (h : Dom s (w₁ ++ w₂)) (h1 : w₁ ≠ []) (h2 : w₂ ≠ []) :
    ∃ s₁ s₂, IsSplit s s₁ s₂ ∧ Dom s₁ w₁ ∧ Dom s₂ w₂ := by
  obtain ⟨s', v, hs, hv, hle⟩ := h
  obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := ext_append_split hv
  have hle₁ : LeSeq (s'.take v₁.length) v₁ := List.forall₂_take_append s' v₁ v₂ hle
  have hle₂ : LeSeq (s'.drop v₁.length) v₂ := List.forall₂_drop_append s' v₁ v₂ hle
  have hs' : s' = s'.take v₁.length ++ s'.drop v₁.length := (List.take_append_drop _ _).symm
  set c₁ := s'.take v₁.length with hc₁
  set c₂ := s'.drop v₁.length with hc₂
  have hv₁0 : v₁ ≠ [] := by
    intro h0; subst h0; exact h1 (ext_nil_right.mp hv₁)
  have hv₂0 : v₂ ≠ [] := by
    intro h0; subst h0; exact h2 (ext_nil_right.mp hv₂)
  have hc₁0 : c₁ ≠ [] := by
    intro h0; rw [h0] at hle₁; exact hv₁0 (List.forall₂_nil_left_iff.mp hle₁)
  have hc₂0 : c₂ ≠ [] := by
    intro h0; rw [h0] at hle₂; exact hv₂0 (List.forall₂_nil_left_iff.mp hle₂)
  rw [hs'] at hs
  rcases ext_split_cases hs hc₁0 hc₂0 with ⟨t₁, t₂, rfl, e1, e2⟩ | ⟨p, z, q, rfl, e1, e2⟩
  · exact ⟨t₁, t₂, Or.inl ⟨ne_nil_of_ext e1 hc₁0, ne_nil_of_ext e2 hc₂0, rfl⟩,
      ⟨c₁, v₁, e1, hv₁, hle₁⟩, ⟨c₂, v₂, e2, hv₂, hle₂⟩⟩
  · exact ⟨p ++ [z], z :: q, Or.inr ⟨p, z, q, rfl, rfl, rfl⟩,
      ⟨c₁, v₁, e1, hv₁, hle₁⟩, ⟨c₂, v₂, e2, hv₂, hle₂⟩⟩

/-! ### Splits and `IsSplit` -/

/-- A split in the sense of `splits` is an `IsSplit`. -/
theorem isSplit_of_mem_splits {y d₁ d₂ : List ℕ} (h : (d₁, d₂) ∈ splits y) : IsSplit y d₁ d₂ := by
  rcases mem_splits.mp h with ⟨f, hf1, hf2, rfl, rfl⟩ | ⟨f, hf1, hf2, rfl, rfl⟩
  · right
    refine ⟨y.take (f - 1), y[f - 1], y.drop f, ?_, ?_, ?_⟩
    · have hd : y.drop (f - 1) = y[f - 1] :: y.drop f := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2; omega
      conv_lhs => rw [← List.take_append_drop (f - 1) y]
      rw [hd]
    · have := List.take_succ_eq_append_getElem (l := y) (i := f - 1) (by omega)
      rwa [Nat.sub_add_cancel hf1] at this
    · rw [List.drop_eq_getElem_cons (by omega)]
      congr 2; omega
  · left
    refine ⟨?_, ?_, (List.take_append_drop f y).symm⟩
    · intro h0
      have h1 : (y.take f).length = f := by simp; omega
      rw [h0] at h1; simp at h1; omega
    · intro h0
      have h1 : (y.drop f).length = y.length - f := by simp
      rw [h0] at h1; simp at h1; omega

/-- An `IsSplit` is a split in the sense of `splits`. -/
theorem mem_splits_of_isSplit {y d₁ d₂ : List ℕ} (h : IsSplit y d₁ d₂) : (d₁, d₂) ∈ splits y := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨p, x, q, rfl, rfl, rfl⟩
  · refine mem_splits.mpr (Or.inr ⟨d₁.length, List.length_pos_iff.mpr h1, ?_, ?_, ?_⟩)
    · simp; exact List.length_pos_iff.mpr h2
    · exact (List.take_left' rfl).symm
    · exact (List.drop_left' rfl).symm
  · refine mem_splits.mpr (Or.inl ⟨p.length + 1, by omega, by simp, ?_, ?_⟩)
    · have : p ++ x :: q = (p ++ [x]) ++ q := by simp
      rw [this, List.take_left' (by simp)]
    · rw [Nat.add_sub_cancel]
      exact (List.drop_left' rfl).symm

/-- An exact sequence is `≡` to the concatenation of the two parts of any of its splits (it is
an extension of it, or equal to it). -/
theorem IsSplit.dom_append {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : Dom a (a₁ ++ a₂) := by
  rcases h with ⟨-, -, rfl⟩ | ⟨p, x, q, rfl, rfl, rfl⟩
  · exact Dom.refl _
  · exact (domEquiv_of_ext (ext_dup p q x)).2

theorem IsSplit.ne_nil_left {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₁ ≠ [] := by
  rcases h with ⟨h1, -, -⟩ | ⟨p, x, q, -, rfl, -⟩
  · exact h1
  · simp

theorem IsSplit.ne_nil_right {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₂ ≠ [] := by
  rcases h with ⟨-, h2, -⟩ | ⟨p, x, q, -, -, rfl⟩
  · exact h2
  · simp

/-! ### The two transports -/

/-- **Split transport, upwards** (general form, no typicality needed).  If `y ≺ a` and `a₁, a₂` is
a split of the exact sequence `a`, then some split of `y` has parts `≺ a₁`, `≺ a₂`. -/
theorem split_up_of_dom {y a a₁ a₂ : List ℕ} (h : Dom y a) (hs : IsSplit a a₁ a₂) :
    ∃ d₁ d₂, (d₁, d₂) ∈ splits y ∧ Dom d₁ a₁ ∧ Dom d₂ a₂ := by
  obtain ⟨d₁, d₂, hd, h1, h2⟩ := dom_append_split (h.trans hs.dom_append) hs.ne_nil_left
    hs.ne_nil_right
  exact ⟨d₁, d₂, mem_splits_of_isSplit hd, h1, h2⟩

end Lax689794Proofs.Seq

end SourceModule30

-- Lax689794Proofs.Chars.IntroPlansMem
section SourceModule31

/-!
# The options of `introPlans`, as inductively described result sets (work package C4, part 3)

`introPlans v N t` enumerates triples `(path, plan, result)`; only the *results* matter for the exact and typical
layers.  Here the set of results is described by recursive propositions in terms of `Seq.splits` (the enumeration by
`Cut`s and `List.range`s is turned into membership in `splits`):

* `WinR v t r c` — `(r, c)` is the replacement subtree and covered vertex set of a region `W` containing the first
  tree node of the run `t` (`winPlans v 0 t`);
* `KidR v ks kids c` — per kid: leave it, or continue into it;
* `WtopR v t r c` — `W` has its topmost node inside the run (`wtopPlans v t`);
* `AttR v N t r` — a new branch hangs at a node of the run (`attachPlans v N t`);
* `IR v N t r` — the results of `introPlans v N t` (inductive family: at the run, or inside a kid).

`mem_introPlans : (∃ path plan, (path, plan, r) ∈ introPlans v N t) ↔ IR v N t r`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## splits, with indices -/

theorem mem_splits_iff {y d1 d2 : List ℕ} : (d1, d2) ∈ splits y ↔
    (∃ f, f < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop f) ∨
    (∃ f, f + 1 < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits]
  constructor
  · rintro (⟨f, h1, h2, rfl, rfl⟩ | ⟨f, h1, h2, rfl, rfl⟩)
    · left; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1⟩
    · right; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1; omega⟩
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left; exact ⟨f + 1, by omega, by omega, rfl, by congr 1⟩
    · right; exact ⟨f + 1, by omega, by omega, rfl, rfl⟩

/-- Splits of a dropped sequence, in terms of the indices of the whole sequence. -/
theorem mem_splits_drop {y d1 d2 : List ℕ} {lo : ℕ} : (d1, d2) ∈ splits (y.drop lo) ↔
    (∃ f, lo ≤ f ∧ f < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop f) ∨
    (∃ f, lo ≤ f ∧ f + 1 < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits_iff]
  simp only [List.length_drop]
  constructor
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left
      have e : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]
    · right
      have e : lo + f + 1 + 1 - lo = f + 1 + 1 := by omega
      have e' : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e']
      · rw [List.drop_drop]; congr 1
  · rintro (⟨f, hlo, h1, rfl, rfl⟩ | ⟨f, hlo, h1, rfl, rfl⟩)
    · left
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega
    · right
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega

/-! ## the descriptions -/

mutual
/-- `W` contains the first tree node of the run `t`: the results `(r, c)` of `winPlans v 0 t`. -/
def WinR (v : ℕ) : CT → CT → Finset ℕ → Prop
  | node S y ks, r, c =>
    (∃ d1 d2, (d1, d2) ∈ splits y ∧ r = node (insert v S) (plus1 d1) [node S d2 ks] ∧ c = S) ∨
    (∃ kids cv, KidR v ks kids cv ∧ r = node (insert v S) (plus1 y) kids ∧ c = S ∪ cv)
/-- Per kid: leave it (covering nothing) or let `W` continue into it. -/
def KidR (v : ℕ) : List CT → List CT → Finset ℕ → Prop
  | [], kids, c => kids = [] ∧ c = ∅
  | k :: ks, kids, c => ∃ k' kids' c1 c2, kids = k' :: kids' ∧ c = c1 ∪ c2 ∧
      ((k' = k ∧ c1 = ∅) ∨ WinR v k k' c1) ∧ KidR v ks kids' c2
end

/-- `W`'s topmost node lies inside the run (`wtopPlans`). -/
def WtopR (v : ℕ) : CT → CT → Finset ℕ → Prop
  | node S y ks, r, c => WinR v (node S y ks) r c ∨
      ∃ d1 d2 X, (d1, d2) ∈ splits y ∧ WinR v (node S d2 ks) X c ∧ r = node S d1 [X]

/-- A new branch hangs at a node of the run (`attachPlans`). -/
def AttR (v : ℕ) (N : Finset ℕ) : CT → CT → Prop
  | node S y ks, r => ∃ chain M, (chain, M) ∈ allChains S N ∧
      (r = node S y (ks ++ [pathSubtree v chain M]) ∨
       ∃ d1 d2, (d1, d2) ∈ splits y ∧ r = node S d1 [pathSubtree v chain M, node S d2 ks])

/-- The results of `introPlans v N t`. -/
inductive IR (v : ℕ) (N : Finset ℕ) : CT → CT → Prop
  | top {S : Finset ℕ} {y : List ℕ} {ks : List CT} {r : CT} {c : Finset ℕ} :
      WtopR v (node S y ks) r c → N ⊆ c → IR v N (node S y ks) r
  | att {S : Finset ℕ} {y : List ℕ} {ks : List CT} {r : CT} :
      N ⊆ S → AttR v N (node S y ks) r → IR v N (node S y ks) r
  | kid {S : Finset ℕ} {y : List ℕ} {pre : List CT} {k : CT} {post : List CT} {r' : CT} :
      IR v N k r' → IR v N (node S y (pre ++ k :: post)) (node S y (pre ++ r' :: post))

/-! ## `winPlans` and `kidChoices` -/

theorem foldl_union_cov (S : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)) :
    l.foldl (fun a c => a ∪ c.2.2) S = S ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
  induction l generalizing S with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih (S ∪ c.2.2), ih (∅ ∪ c.2.2)]
    simp [Finset.union_assoc]

mutual
theorem winPlans_mem_rec (v : ℕ) (lo : ℕ) : ∀ (t : CT) (r : CT) (c : Finset ℕ),
    (∃ w, (w, r, c) ∈ winPlans v lo t) ↔ WinR v (node t.S (t.y.drop lo) t.kids) r c
  | node S y ks, r, c => by
    simp only [CT.S, CT.y, CT.kids, winPlans, List.mem_append, List.mem_map, WinR]
    constructor
    · rintro ⟨w, ((⟨f, hf, h⟩ | ⟨f, hf, h⟩) | ⟨combo, hcombo, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; left; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; right; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨combo.map (·.2.1), combo.foldl (fun a c => a ∪ c.2.2) ∅,
          (kidChoices_mem_rec v ks _ _).1 ⟨combo, hcombo, rfl, rfl⟩, rfl, foldl_union_cov _ _⟩
    · rintro (⟨d1, d2, hd, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩)
      · rw [mem_splits_drop] at hd
        rcases hd with ⟨f, hlo, hf, rfl, rfl⟩ | ⟨f, hlo, hf, rfl, rfl⟩
        · exact ⟨_, Or.inl (Or.inl ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
        · exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
      · obtain ⟨combo, hcombo, rfl, rfl⟩ := (kidChoices_mem_rec v ks kids cv).2 hk
        exact ⟨_, Or.inr ⟨combo, hcombo, by rw [foldl_union_cov]⟩⟩
theorem kidChoices_mem_rec (v : ℕ) : ∀ (ks : List CT) (kids : List CT) (cv : Finset ℕ),
    (∃ combo ∈ kidChoices v ks, combo.map (·.2.1) = kids ∧ combo.foldl (fun a c => a ∪ c.2.2) ∅ = cv) ↔
      KidR v ks kids cv
  | [], kids, cv => by
    simp only [kidChoices, List.mem_singleton, KidR]
    constructor
    · rintro ⟨combo, rfl, rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
  | k :: ks, kids, cv => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map, KidR]
    constructor
    · rintro ⟨combo, ⟨o, ho, combo', hcombo', rfl⟩, rfl, rfl⟩
      have hrec := (kidChoices_mem_rec v ks (combo'.map (·.2.1)) (combo'.foldl (fun a c => a ∪ c.2.2) ∅)).1
        ⟨combo', hcombo', rfl, rfl⟩
      refine ⟨o.2.1, combo'.map (·.2.1), o.2.2, combo'.foldl (fun a c => a ∪ c.2.2) ∅, rfl, ?_, ?_, hrec⟩
      · simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · rcases List.mem_cons.1 ho with rfl | ho2
        · left; exact ⟨rfl, rfl⟩
        · right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho2
          have := (winPlans_mem_rec v 0 k p.2.1 p.2.2).1 ⟨p.1, hp⟩
          cases k with
          | node Sk yk kk => exact this
    · rintro ⟨k', kids', c1, c2, rfl, rfl, hk, hrec⟩
      obtain ⟨combo', hcombo', rfl, rfl⟩ := (kidChoices_mem_rec v ks kids' c2).2 hrec
      rcases hk with ⟨hk1, rfl⟩ | hw
      · subst hk1
        refine ⟨(none, k', ∅) :: combo', ⟨(none, k', ∅), by simp, combo', hcombo', rfl⟩, rfl, ?_⟩
        simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · obtain ⟨w, hw'⟩ := (winPlans_mem_rec v 0 k k' c1).2 (by cases k with | node Sk yk kk => exact hw)
        refine ⟨(some w, k', c1) :: combo', ⟨(some w, k', c1), ?_, combo', hcombo', rfl⟩, rfl, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(w, k', c1), hw', rfl⟩)
        · simp only [List.foldl_cons]
          rw [foldl_union_cov]; simp
end

theorem winPlans_mem_pair : (type_of% @winPlans_mem_rec) ∧ (type_of% @kidChoices_mem_rec) :=
  ⟨@winPlans_mem_rec, @kidChoices_mem_rec⟩

theorem winPlans_mem : type_of% @winPlans_mem_rec := winPlans_mem_pair.1

/-! ## `wtopPlans` and `attachPlans` -/

theorem winPlans_mem0 (v : ℕ) (k : CT) (r : CT) (c : Finset ℕ) :
    (∃ w, (w, r, c) ∈ winPlans v 0 k) ↔ WinR v k r c := by
  rw [winPlans_mem]
  cases k with
  | node Sk yk kk => exact Iff.rfl

theorem wtopPlans_mem (v : ℕ) (t : CT) (r : CT) (c : Finset ℕ) :
    (∃ p, (p, r, c) ∈ wtopPlans v t) ↔ WtopR v t r c := by
  cases t with
  | node S y ks =>
    simp only [wtopPlans, WtopR, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨pl, ((⟨⟨w, r0, c0⟩, hp, h⟩ | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩) | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (winPlans_mem0 v (node S y ks) r0 c0).1 ⟨w, hp⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v f (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v (f + 1) (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        have := List.mem_range.1 hf
        rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
    · rintro (hw | ⟨d1, d2, X, hd, hw, rfl⟩)
      · obtain ⟨w, hp⟩ := (winPlans_mem0 v (node S y ks) r c).2 hw
        exact ⟨_, Or.inl (Or.inl ⟨(w, r, c), hp, rfl⟩)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v f (node S y ks) X c).2 hw
          exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, (w, X, c), hp, rfl⟩)⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v (f + 1) (node S y ks) X c).2 hw
          exact ⟨_, Or.inr ⟨f, List.mem_range.2 (by omega), (w, X, c), hp, rfl⟩⟩

theorem attachPlans_mem (v : ℕ) (N : Finset ℕ) (t : CT) (r : CT) :
    (∃ p, (p, r) ∈ attachPlans v N t) ↔ AttR v N t r := by
  cases t with
  | node S y ks =>
    simp only [attachPlans, AttR, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨pl, ⟨chain, M⟩, hcm, ((h | ⟨f, hf, h⟩) | ⟨f, hf, h⟩)⟩
      · refine ⟨chain, M, hcm, Or.inl ?_⟩
        simp only [Prod.mk.injEq] at h
        exact h.2
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop f, ?_, ?_⟩⟩
        · rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop (f + 1), ?_, ?_⟩⟩
        · have := List.mem_range.1 hf
          rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
    · rintro ⟨chain, M, hcm, (rfl | ⟨d1, d2, hd, rfl⟩)⟩
      · exact ⟨_, (chain, M), hcm, Or.inl (Or.inl rfl)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · exact ⟨_, (chain, M), hcm, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, rfl⟩)⟩
        · exact ⟨_, (chain, M), hcm, Or.inr ⟨f, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## `introPlans` -/

theorem IR_to_introKids (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (k : CT) (r' : CT)
    (hk : ∃ path plan, (path, plan, r') ∈ introPlans v N k) :
    ∀ (pre0 pre post : List CT),
      ∃ path plan, (path, plan, node S y (pre0 ++ pre ++ r' :: post)) ∈ introKids v N S y pre0 (pre ++ k :: post) := by
  intro pre0 pre
  induction pre generalizing pre0 with
  | nil =>
    intro post
    obtain ⟨path, plan, hp⟩ := hk
    refine ⟨pre0.length :: path, plan, ?_⟩
    simp only [introKids, List.mem_append, List.mem_map, List.nil_append, List.append_nil]
    left
    exact ⟨(path, plan, r'), hp, rfl⟩
  | cons k0 pre ih =>
    intro post
    obtain ⟨path, plan, hp⟩ := ih (pre0 ++ [k0]) post
    refine ⟨path, plan, ?_⟩
    simp only [introKids, List.cons_append, List.mem_append]
    right
    simpa [List.append_assoc] using hp

mutual
theorem introPlans_toIR_rec (v : ℕ) (N : Finset ℕ) : ∀ (t : CT) (r : CT),
    (∃ path plan, (path, plan, r) ∈ introPlans v N t) → IR v N t r
  | node S y ks, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    rcases h with (⟨⟨p, r0, c0⟩, ⟨hp, hN⟩, h⟩ | h) | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact IR.top ((wtopPlans_mem v (node S y ks) r0 c0).1 ⟨p, hp⟩) hN
    · split_ifs at h with hNS
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨p, r0⟩, hp, -, -, rfl⟩ := h
        exact IR.att hNS ((attachPlans_mem v N (node S y ks) r0).1 ⟨p, hp⟩)
      · simp at h
    · obtain ⟨pre2, k, post, r', rfl, hk, rfl⟩ := introKids_toIR_rec v N S y ks [] r ⟨pa, pl, h⟩
      simpa using IR.kid (pre := pre2) (post := post) hk
theorem introKids_toIR_rec (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) :
    ∀ (ks pre : List CT) (r : CT), (∃ path plan, (path, plan, r) ∈ introKids v N S y pre ks) →
      ∃ pre2 k post r', ks = pre2 ++ k :: post ∧ IR v N k r' ∧ r = node S y (pre ++ pre2 ++ r' :: post)
  | [], pre, r, h => by obtain ⟨pa, pl, h⟩ := h; simp [introKids] at h
  | k :: post, pre, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introKids, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨path, plan, r'⟩, hp, h⟩ | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨[], k, post, r', rfl, introPlans_toIR_rec v N k r' ⟨path, plan, hp⟩, by simp⟩
    · obtain ⟨pre2, k2, post2, r2, rfl, hk, rfl⟩ := introKids_toIR_rec v N S y post (pre ++ [k]) r ⟨pa, pl, h⟩
      exact ⟨k :: pre2, k2, post2, r2, by simp, hk, by simp⟩
end

theorem introPlans_toIR_pair : (type_of% @introPlans_toIR_rec) ∧ (type_of% @introKids_toIR_rec) :=
  ⟨@introPlans_toIR_rec, @introKids_toIR_rec⟩

theorem introPlans_toIR : type_of% @introPlans_toIR_rec := introPlans_toIR_pair.1

theorem IR_toPlans (v : ℕ) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    ∃ path plan, (path, plan, r) ∈ introPlans v N t := by
  induction h with
  | @top S y ks r c hw hN =>
    obtain ⟨p, hp⟩ := (wtopPlans_mem v (node S y ks) r c).2 hw
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨(p, r, c), ⟨hp, hN⟩, rfl⟩)
  | @att S y ks r hNS ha =>
    obtain ⟨p, hp⟩ := (attachPlans_mem v N (node S y ks) r).2 ha
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, if_pos hNS]
    exact Or.inl (Or.inr (List.mem_map.2 ⟨(p, r), hp, rfl⟩))
  | @kid S y pre k post r' hk ih =>
    obtain ⟨path, plan, hp⟩ := IR_to_introKids v N S y k r' ih [] pre post
    refine ⟨path, plan, ?_⟩
    simp only [introPlans, List.mem_append]
    right
    simpa using hp

end Lax689794Proofs.Chars

end SourceModule31

-- Lax689794Proofs.Chars.IntroMono
section SourceModule32

/-!
# `introC_mono` (work package C4, part 4)

The options of the introduction are monotone for `DomC`: `IR_mono` says that for `DomC t t'` every option `r'` of
`t'` is `DomC`-dominated by an option `r` of `t` (raw results, before `norm`); `introC_mono` follows by `norm_mono`.

The engine is the split transport of `Seq/Transport.lean`: a cut of the (longer, larger) sequence `y'` is an `IsSplit`
of it, `split_up_of_dom` produces a split of `y` whose parts dominate the two parts.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem dom_plus1 {a b : List ℕ} (h : Dom a b) : Dom (plus1 a) (plus1 b) :=
  Dom.map_mono (fun x y h => Nat.add_le_add_right h 1) h

theorem domCL_append : ∀ {a b c d : List CT}, DomCL a b → DomCL c d → DomCL (a ++ c) (b ++ d)
  | [], [], c, d, _, h2 => h2
  | [], _ :: _, _, _, h1, _ => h1.elim
  | _ :: _, [], _, _, h1, _ => h1.elim
  | a :: as, b :: bs, c, d, h1, h2 => ⟨h1.1, domCL_append h1.2 h2⟩

theorem domCL_split {ks : List CT} : ∀ {pre : List CT} {k : CT} {post : List CT},
    DomCL ks (pre ++ k :: post) →
    ∃ pre0 k0 post0, ks = pre0 ++ k0 :: post0 ∧ DomCL pre0 pre ∧ DomC k0 k ∧ DomCL post0 post := by
  intro pre
  induction pre generalizing ks with
  | nil =>
    intro k post h
    cases ks with
    | nil => exact h.elim
    | cons k0 ks0 => exact ⟨[], k0, ks0, rfl, trivial, h.1, h.2⟩
  | cons p pre ih =>
    intro k post h
    cases ks with
    | nil => exact h.elim
    | cons k1 ks1 =>
      obtain ⟨pre0, k0, post0, rfl, h1, h2, h3⟩ := ih (ks := ks1) h.2
      exact ⟨k1 :: pre0, k0, post0, rfl, ⟨h.1, h1⟩, h2, h3⟩

mutual
theorem winR_mono_rec (v : ℕ) : ∀ (t t' : CT), DomC t t' → ∀ (r' : CT) (c : Finset ℕ), WinR v t' r' c →
    ∃ r, WinR v t r c ∧ DomC r r'
  | node S y ks, node S' y' ks', h, r', c, hw => by
    obtain ⟨rfl, hy, hk⟩ := h
    rcases hw with ⟨d1', d2', hd', rfl, rfl⟩ | ⟨kids', cv, hkid, rfl, rfl⟩
    · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
      exact ⟨_, Or.inl ⟨d1, d2, hd, rfl, rfl⟩, rfl, dom_plus1 h1, ⟨⟨rfl, h2, hk⟩, trivial⟩⟩
    · obtain ⟨kids, hkid2, hk2⟩ := kidR_mono_rec v ks ks' hk kids' cv hkid
      exact ⟨_, Or.inr ⟨kids, cv, hkid2, rfl, rfl⟩, rfl, dom_plus1 hy, hk2⟩
theorem kidR_mono_rec (v : ℕ) : ∀ (ks ks' : List CT), DomCL ks ks' → ∀ (kids' : List CT) (c : Finset ℕ),
    KidR v ks' kids' c → ∃ kids, KidR v ks kids c ∧ DomCL kids kids'
  | [], [], _, kids', c, hk => by obtain ⟨rfl, rfl⟩ := hk; exact ⟨[], ⟨rfl, rfl⟩, trivial⟩
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | k :: ks, k' :: ks', h, kids', c, hk => by
    obtain ⟨k'', kids'', c1, c2, rfl, rfl, hkk, hrec⟩ := hk
    obtain ⟨kidsR, hrec2, hd2⟩ := kidR_mono_rec v ks ks' h.2 kids'' c2 hrec
    rcases hkk with ⟨rfl, rfl⟩ | hw
    · exact ⟨k :: kidsR, ⟨k, kidsR, ∅, c2, rfl, rfl, Or.inl ⟨rfl, rfl⟩, hrec2⟩, h.1, hd2⟩
    · obtain ⟨r, hr, hd⟩ := winR_mono_rec v k k' h.1 k'' c1 hw
      exact ⟨r :: kidsR, ⟨r, kidsR, c1, c2, rfl, rfl, Or.inr hr, hrec2⟩, hd, hd2⟩
end

theorem winR_mono_pair : (type_of% @winR_mono_rec) ∧ (type_of% @kidR_mono_rec) :=
  ⟨@winR_mono_rec, @kidR_mono_rec⟩

theorem winR_mono : type_of% @winR_mono_rec := winR_mono_pair.1

theorem wtopR_mono (v : ℕ) {t t' : CT} (h : DomC t t') {r' : CT} {c : Finset ℕ} (hw : WtopR v t' r' c) :
    ∃ r, WtopR v t r c ∧ DomC r r' := by
  cases t with
  | node S y ks =>
    cases t' with
    | node S' y' ks' =>
      obtain ⟨rfl, hy, hk⟩ := h
      rcases hw with hw | ⟨d1', d2', X', hd', hX', rfl⟩
      · obtain ⟨r, hr, hd⟩ := winR_mono v (node S y ks) (node S y' ks') ⟨rfl, hy, hk⟩ r' c hw
        exact ⟨r, Or.inl hr, hd⟩
      · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
        obtain ⟨X, hX, hXd⟩ := winR_mono v (node S d2 ks) (node S d2' ks') ⟨rfl, h2, hk⟩ X' c hX'
        exact ⟨node S d1 [X], Or.inr ⟨d1, d2, X, hd, hX, rfl⟩, ⟨rfl, h1, ⟨hXd, trivial⟩⟩⟩

theorem attR_mono (v : ℕ) (N : Finset ℕ) {t t' : CT} (h : DomC t t') {r' : CT} (ha : AttR v N t' r') :
    ∃ r, AttR v N t r ∧ DomC r r' := by
  cases t with
  | node S y ks =>
    cases t' with
    | node S' y' ks' =>
      obtain ⟨rfl, hy, hk⟩ := h
      obtain ⟨chain, M, hcm, hr⟩ := ha
      rcases hr with rfl | ⟨d1', d2', hd', rfl⟩
      · refine ⟨node S y (ks ++ [pathSubtree v chain M]), ⟨chain, M, hcm, Or.inl rfl⟩, rfl, hy, ?_⟩
        exact domCL_append hk ⟨DomC.refl _, trivial⟩
      · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
        exact ⟨node S d1 [pathSubtree v chain M, node S d2 ks], ⟨chain, M, hcm, Or.inr ⟨d1, d2, hd, rfl⟩⟩,
          rfl, h1, ⟨DomC.refl _, ⟨rfl, h2, hk⟩, trivial⟩⟩

/-- **Monotonicity of the options** (raw results). -/
theorem IR_mono (v : ℕ) (N : Finset ℕ) {t' r' : CT} (h : IR v N t' r') :
    ∀ t : CT, DomC t t' → ∃ r, IR v N t r ∧ DomC r r' := by
  induction h with
  | @top S y ks r c hw hN =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, -, -⟩ := id ht
      obtain ⟨r0, hr0, hd⟩ := wtopR_mono v ht hw
      exact ⟨r0, IR.top hr0 hN, hd⟩
  | @att S y ks r hNS ha =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, -, -⟩ := id ht
      obtain ⟨r0, hr0, hd⟩ := attR_mono v N ht ha
      exact ⟨r0, IR.att hNS hr0, hd⟩
  | @kid S y pre k post r' hk ih =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, hy, hks⟩ := ht
      obtain ⟨pre0, k0, post0, rfl, h1, h2, h3⟩ := domCL_split hks
      obtain ⟨r0, hr0, hd⟩ := ih k0 h2
      exact ⟨node S0 y0 (pre0 ++ r0 :: post0), IR.kid hr0, rfl, hy,
        domCL_append h1 ⟨hd, h3⟩⟩

/-- `Dom` is monotone for the maximal entry. -/
theorem foldr_max_dom_le {a b : List ℕ} (h : Dom a b) : a.foldr max 0 ≤ b.foldr max 0 := by
  rw [foldr_max_le_iff]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h.exists_le hx
  have : y ≤ b.foldr max 0 := (foldr_max_le_iff.1 le_rfl) y hy
  omega

mutual
theorem maxEntry_dom_le_rec : ∀ {a b : CT}, DomC a b → maxEntry a ≤ maxEntry b
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    simp only [maxEntry]
    exact max_le_max (foldr_max_dom_le hy) (maxEntryL_domL_le_rec hk)
theorem maxEntryL_domL_le_rec : ∀ {a b : List CT}, DomCL a b → maxEntryL a ≤ maxEntryL b
  | [], [], _ => le_rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | k :: ks, k' :: ks', h => by
    simp only [maxEntryL]
    exact max_le_max (maxEntry_dom_le_rec h.1) (maxEntryL_domL_le_rec h.2)
end

theorem maxEntry_dom_le_pair : (type_of% @maxEntry_dom_le_rec) ∧ (type_of% @maxEntryL_domL_le_rec) :=
  ⟨@maxEntry_dom_le_rec, @maxEntryL_domL_le_rec⟩

theorem maxEntry_dom_le : type_of% @maxEntry_dom_le_rec := maxEntry_dom_le_pair.1

/-- Membership in `introC` in terms of the described results. -/
theorem mem_introC {kmax v : ℕ} {N : Finset ℕ} {t c : CT} :
    c ∈ introC kmax v N t ↔ ∃ r, IR v N t r ∧ norm r = c ∧ c.maxEntry ≤ kmax := by
  unfold introC
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, hk⟩
    exact ⟨r, introPlans_toIR v N t r ⟨path, plan, hp⟩, rfl, by simpa using hk⟩
  · rintro ⟨r, hr, rfl, hk⟩
    obtain ⟨path, plan, hp⟩ := IR_toPlans v N hr
    exact ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, by simpa using hk⟩

/-- **`introC` is monotone** (Split transport lifted along the plans of the introduction). -/
theorem introC_mono (kmax v : ℕ) (N : Finset ℕ) {a a' : CT} (h : DomC a a') :
    ∀ c' ∈ introC kmax v N a', ∃ c ∈ introC kmax v N a, DomC c c' := by
  intro c' hc'
  obtain ⟨r', hr', rfl, hk⟩ := mem_introC.1 hc'
  obtain ⟨r, hr, hd⟩ := IR_mono v N hr' a h
  have hd' := norm_mono hd
  exact ⟨norm r, mem_introC.2 ⟨r, hr, rfl, (maxEntry_dom_le hd').trans hk⟩, hd'⟩

end Lax689794Proofs.Chars

end SourceModule32

-- Lax689794Proofs.Chars.IntroSetup
section SourceModule33

/-! ### `Lax689794Proofs.Chars.IntroNorm` -/

/-!
# Normal-form algebra for the introduce case (work package C4, part 5)

* `normF_merge` — the merge law: an already normalised run merged into a parent of the same label;
* `align` — comparison of two normal-form computations whose kid lists are permutations of each other
  (`normF_perm` with the keys of the target distinct, then `normF_mono`);
* `Nested σ p` — every label lies inside its parent's, the root inside `σ` ("junk"); it is exactly
  `keep σ (norm p) = false`, and such a tree normalises to a single leaf run.
-/

/-! ## the merge law -/

/-! ## comparison of normal-form computations up to a permutation of the kids -/

/-! ## junk: nested run trees -/

/-! ## non-empty run sequences survive `norm` -/

/-! ### `Lax689794Proofs.Chars.IntroFT` -/

/-!
# Flagged profile trees (work package C4, part 6)

The introduction of a vertex `v` changes a decomposition `t` (of `G[U ∪ {v}]`) only at the region `W` of the nodes whose
bag contains `v`: `t.restrict U` and `t` have the same tree.  A *flagged profile tree* `FT.node S e w ks` records, per
node, the label `S = X ∩ B`, the size `e = |X ∩ U|` (of the restriction) and the flag `w = [v ∈ X]`; then

* `uT P` — the profile of the restriction (label `S`, size `e`): the source `a := norm (uT P)`;
* `fT v P` — the profile of the full tree (label `S ∪ {v}` and size `e + 1` on the flagged nodes): the target
  `T := norm (fT v P)`.

`FOk v P` (well-formedness): `v ∉ S` and `|S| ≤ e` at every node, and the flags form a connected region (a flagged
node has only flagged occupied kids; an unflagged node has at most one occupied kid).

Facts (prune / flag correspondences, all consequences of `keep σ (norm p) = false ↔ Nested σ p`):
* below a flagged node, `Nested (insert v σ) (fT v K) ↔ Nested σ (uT K)` (`keep_flag`);
* an occupied subtree below an unflagged parent is never pruned (`keep_occ`).
-/

/-! ## unflagged trees -/

/-! ## labels and vertices -/

/-! ## flag correspondences -/

/-! ### `Lax689794Proofs.Chars.IntroJunk` -/

section

/-!
# Case (b): the region `W` lies in a junk subtree (work package C4, part 7)

`junk_branch`: if the occupied subtree `K` is junk below a run labelled `σ` (`Nested σ (uT K)`), then `norm (fT v K)` is
a branch of strictly nested labels ending in the leaf `S_w ∪ {v}` — dominating the plan's branch `pathSubtree v chain M`
for some `(chain, M) ∈ allChains σ N`.  (The plan's runs carry the sizes of their *labels*, the real ones are larger.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## sequences dominating a singleton -/

/-! ## induction principle for `FT` -/


theorem pathSubtree_nil (v : ℕ) (M : Finset ℕ) : pathSubtree v [] M = CT.node (insert v M) [M.card + 1] [] := rfl

theorem pathSubtree_cons (v : ℕ) (X : Finset ℕ) (r : List (Finset ℕ)) (M : Finset ℕ) :
    pathSubtree v (X :: r) M = CT.node X [X.card] [pathSubtree v r M] := rfl

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.IntroPrefix` -/

/-!
# Prefixing a run with an exact chain (work package C4, part 8)

If the run `k = node S yk kk` has the same label as its (single non-junk) parent node of size `s`, the normal form
merges them into one run whose sequence is `typical (s ++ yk)`.  The options of `k`, and the options that end exactly at
the junction, lift *syntactically* to the options of the *exact* run `k' = node S (s ++ yk) kk` (cut indices shift by
`|s|`); `IR_mono` then moves them to the typical run.

* `winR_prefix`   — parent flagged, `W` continues into `k`  (`r ↦ preC (plus1 s) r`);
* `winR_end`      — parent flagged, `W` ends at the junction;
* `wtopR_wrap`    — parent unflagged, `W` starts at the root of `k`  (`r ↦ node S s [r]`);
* `IR_prefix`     — parent unflagged, any option of `k`;
* `attR_junction` — parent unflagged, a new branch hangs at the parent node.
-/

/-! ### `Lax689794Proofs.Chars.IntroSetup` -/

/-!
# Set-up for the main induction of `char_intro_dom` (work package C4, part 9)

The source `a = norm (uT P)` and the target `T = norm (fT v P)` of a flagged profile tree `P = node S e w ks` are both
`normF` of a list of kids obtained from the kept kids; on the source side the kept kids are sorted by key
(`order`).  Shapes of `a`: *non-merge* (`node S [e] (order.map gA)`) or *merge* (a single kept kid with the same label).
-/

/-! ## comparing normal forms up to a permutation -/

end SourceModule33

-- Lax689794Proofs.Chars.MergeIface
section SourceModule34

/-! ### `Lax689794Proofs.Seq.RingRealise` -/

section

/-!
# Realising a typical ring sum on exact sequences (S1)

`ringTyp (τ a) (τ b)` is computed from the *typical* forms; every element `d` of it is realised, up to
`≺`, by a genuine element `c ∈ a ⊕ b` of the exact sequences: `τ c ≺ d`.  This is
Lemma 3.13 applied to `a ≡ τ a`, `b ≡ τ b` (compare `ringTyp_cover_right`).
-/

namespace Lax689794Proofs.Seq

/-- **Ring-sum realisation.**  If `d ∈ ringTyp (τ a) (τ b)` then some `c ∈ a ⊕ b` has `τ c ≺ d`.
(For `a = []` the hypothesis is void, since `ringTyp [] _ = ∅`.) -/
theorem ringSum_realise {a b d : List ℕ} (h : d ∈ ringTyp (typical a) (typical b)) :
    ∃ c, RingSum a b c ∧ Dom (typical c) d := by
  by_cases ha : a = []
  · subst ha
    simp [ringTyp, typical] at h
  · obtain ⟨c, hc, hd⟩ := ringTyp_cover_right ha h
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_ringTyp ha).mp hc
    exact ⟨c₀, hc₀, hd⟩

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Chars.MergeAR` -/

section

/-!
# `mergeAR`: existence and unfolding (C3, realisation of the join)

* `F3`, `F4` — aligned lists;
* `joinC_inv`, `joinKids_F3` — inversion of `joinC`;
* `mergeKids_F4`, `mergeAR_inv` — unfolding of `mergeAR = some`;
* `mergeAR_exists` — the merge succeeds for every option `c ∈ joinC …` of two analyses with non-empty chains.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## aligned lists -/

/-- `P` holds of aligned triples. -/
def F3 {α β γ : Type} (P : α → β → γ → Prop) : List α → List β → List γ → Prop
  | [], [], [] => True
  | a :: as, b :: bs, c :: cs => P a b c ∧ F3 P as bs cs
  | _, _, _ => False

/-- `P` holds of aligned quadruples. -/
def F4 {α β γ δ : Type} (P : α → β → γ → δ → Prop) : List α → List β → List γ → List δ → Prop
  | [], [], [], [] => True
  | a :: as, b :: bs, c :: cs, d :: ds => P a b c d ∧ F4 P as bs cs ds
  | _, _, _, _ => False

theorem F4.length_eq {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      as.length = bs.length ∧ as.length = cs.length ∧ as.length = ds.length
  | [], [], [], [], _ => ⟨rfl, rfl, rfl⟩
  | a :: as, b :: bs, c :: cs, d :: ds, h => by
    have := F4.length_eq h.2
    simp only [List.length_cons]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## inversion of `joinC` -/

theorem joinC_inv {kmax : ℕ} {S S' : Finset ℕ} {y y' : List ℕ} {ks ks' : List CT} {c : CT}
    (h : c ∈ joinC kmax (node S y ks) (node S' y' ks')) :
    S = S' ∧ ks.length = ks'.length ∧ ∃ d kk, c = node S d kk ∧ kk ∈ joinKids kmax ks ks' ∧
      d ∈ (((ringTypList y y').map (fun d => d.map (· - S.card))).dedup.filter (fun d => d.all (· ≤ kmax))) := by
  unfold joinC at h
  by_cases hc : S = S' ∧ ks.length = ks'.length
  · rw [if_pos hc] at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨kk, hkk, d, hd, rfl⟩ := h
    exact ⟨hc.1, hc.2, d, kk, rfl, hkk, hd⟩
  · rw [if_neg hc] at h
    simp at h

theorem joinKids_F3 (kmax : ℕ) {f g : AR → CT} : ∀ (ka kb : List AR) (kk : List CT),
    kk ∈ joinKids kmax (ka.map f) (kb.map g) → F3 (fun a b c => c ∈ joinC kmax (f a) (g b)) ka kb kk := by
  intro ka
  induction ka with
  | nil =>
    intro kb kk h
    cases kb with
    | nil => simp only [List.map_nil, joinKids, List.mem_singleton] at h; subst h; trivial
    | cons b kb => simp [joinKids] at h
  | cons a ka ih =>
    intro kb kk h
    cases kb with
    | nil => simp [joinKids] at h
    | cons b kb =>
      simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, hc, kk', hkk', rfl⟩ := h
      exact ⟨hc, ih kb kk' hkk'⟩

/-! ## unfolding `mergeAR` -/

theorem mergeKids_F4 : ∀ (ka kb : List AR) (tk : List CT) (ks : List AR), mergeKids ka kb tk = some ks →
    F4 (fun a b t m => mergeAR a b t = some m) ka kb tk ks := by
  intro ka
  induction ka with
  | nil =>
    intro kb tk ks h
    cases kb <;> cases tk <;> simp [mergeKids] at h
    subst h; trivial
  | cons a ka ih =>
    intro kb tk ks h
    cases kb with
    | nil => cases tk <;> simp [mergeKids] at h
    | cons b kb =>
      cases tk with
      | nil => simp [mergeKids] at h
      | cons t tk =>
        simp only [mergeKids] at h
        obtain ⟨r, hr, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h2
        exact ⟨hr, ih kb tk rest hrest⟩

theorem mergeAR_inv {S S' : Finset ℕ} {na nb : List CNode} {ka kb : List AR} {T : Finset ℕ} {ty : List ℕ}
    {tk : List CT} {M : AR}
    (h : mergeAR (.run S na ka) (.run S' nb kb) (.node T ty tk) = some M) :
    ∃ Q kM, findPath (na.map (fun n => n.bag.card)) (nb.map (fun n => n.bag.card)) S.card ty = some Q ∧
      mergeKids ka kb tk = some kM ∧ M = .run S (mergeChain na nb none Q) kM := by
  unfold mergeAR at h
  split at h
  · simp at h
  · rename_i Q hQ
    obtain ⟨kM, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨Q, kM, hQ, hk, rfl⟩

/-! ## existence of the merge -/

/-- The path on the exact sequences behind a join option. -/
theorem exists_findPath {sa sb : List ℕ} {s kmax : ℕ} {d : List ℕ} (ha : sa ≠ []) (hb : sb ≠ [])
    (hd : d ∈ (((ringTypList (typical sa) (typical sb)).map (fun d => d.map (· - s))).dedup.filter
      (fun d => d.all (· ≤ kmax)))) : ∃ Q, findPath sa sb s d = some Q := by
  rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd
  obtain ⟨⟨e, he, rfl⟩, -⟩ := hd
  have he' := mem_ringTypList.1 he
  obtain ⟨c0, hc0, hdom⟩ := ringSum_realise he'
  obtain ⟨c', hc', -, hty, -⟩ := RingSum.short hc0 ha
  obtain ⟨Q, hQ, rfl⟩ := (mem_pathSums_iff ha hb).1 hc'
  have hdom' : Dom ((typical (pathSum sa sb Q)).map (· - s)) (e.map (· - s)) := by
    rw [hty]
    exact hdom.map_mono (fun x y h => Nat.sub_le_sub_right h s)
  exact findPath_complete hQ hdom' ha hb

theorem mergeKids_exists (kmax : ℕ) : ∀ (ka kb : List AR) (kk : List CT),
    (∀ k ∈ ka, ∀ (A' : AR) (c : CT), AR.All (fun _ c => c ≠ []) k → AR.All (fun _ c => c ≠ []) A' →
      c ∈ joinC kmax (AR.charF Finset.card k) (AR.charF Finset.card A') → ∃ M, mergeAR k A' c = some M) →
    (∀ k ∈ ka, AR.All (fun _ c => c ≠ []) k) → (∀ k ∈ kb, AR.All (fun _ c => c ≠ []) k) →
    kk ∈ joinKids kmax (ka.map (AR.charF Finset.card)) (kb.map (AR.charF Finset.card)) →
    ∃ ks, mergeKids ka kb kk = some ks := by
  intro ka
  induction ka with
  | nil =>
    intro kb kk _ _ _ h
    cases kb with
    | nil => simp only [List.map_nil, joinKids, List.mem_singleton] at h; subst h; exact ⟨[], rfl⟩
    | cons b kb => simp [joinKids] at h
  | cons a ka ih =>
    intro kb kk hex hna hnb h
    cases kb with
    | nil => simp [joinKids] at h
    | cons b kb =>
      simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, hc, kk', hkk', rfl⟩ := h
      obtain ⟨M, hM⟩ := hex a (by simp) b c (hna a (by simp)) (hnb b (by simp)) hc
      obtain ⟨ks, hks⟩ := ih kb kk' (fun k hk => hex k (List.mem_cons_of_mem _ hk))
        (fun k hk => hna k (List.mem_cons_of_mem _ hk)) (fun k hk => hnb k (List.mem_cons_of_mem _ hk)) hkk'
      exact ⟨M :: ks, by simp only [mergeKids, hM, hks, Option.bind_some, Option.map_some]⟩

/-- Every option of the join of two analyses (with non-empty chains everywhere) is realised by `mergeAR`. -/
theorem mergeAR_exists (kmax : ℕ) : ∀ (A : AR) (A' : AR) (c : CT),
    AR.All (fun _ c => c ≠ []) A → AR.All (fun _ c => c ≠ []) A' →
    c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') → ∃ M, mergeAR A A' c = some M := by
  intro A
  induction A using AR.ind with
  | _ S na ka ih =>
    intro A' c hA hA' hc
    obtain ⟨S', nb, kb⟩ := A'
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, rfl, hkk, hd⟩ := joinC_inv hc
    have hna : na ≠ [] := hA.here
    have hnb : nb ≠ [] := hA'.here
    obtain ⟨Q, hQ⟩ := exists_findPath (s := S.card) (kmax := kmax) (sa := na.map (fun n => n.bag.card))
      (sb := nb.map (fun n => n.bag.card)) (by simpa using hna) (by simpa using hnb) (by
        simpa [List.map_map, Function.comp_def] using hd)
    obtain ⟨ks, hks⟩ := mergeKids_exists kmax ka kb kk
      (fun k hk A'' c' hk' hA'' hc' => ih k hk A'' c' hk' hA'' hc')
      (fun k hk => hA.kid hk) (fun k hk => hA'.kid hk) (by simpa [AR.charFL_eq] using hkk)
    refine ⟨.run S (mergeChain na nb none Q) ks, ?_⟩
    unfold mergeAR
    rw [hQ]
    simp only [hks, Option.map_some]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeBasic` -/

section

/-!
# Chains of an analysis as trees: indexing, local `Conn` facts, and the generic step for a merged node (C3)

* `cbag`, `cjunk`, `succL` — the `i`-th node of a chain `n` with tail `K`: its bag, its junk, and what hangs below it;
* `chainToRT_drop` — `chainToRT (n.drop i) K = node (cbag n i) (cjunk n i ++ succL n K i)`;
* `local_facts` — the local `Conn` conditions at the `i`-th node;
* `conn_merged_node` — the *generic step*: the `Conn` condition of a node whose bag is the union of an `A`-bag and a
  `B`-bag, given the local facts of both sides and of the successors.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## indexing a chain -/

def cbag (n : List CNode) (i : ℕ) : Finset ℕ := (n.getD i ⟨∅, []⟩).bag

def cjunk (n : List CNode) (i : ℕ) : List RT := (n.getD i ⟨∅, []⟩).junk

/-- What hangs below the `i`-th node: the rest of the chain, or the tail of the chain. -/
def succL (n : List CNode) (K : List RT) (i : ℕ) : List RT :=
  if i + 1 < n.length then [AR.chainToRT (n.drop (i + 1)) K] else K

theorem getD_chain {n : List CNode} {i : ℕ} (hi : i < n.length) : n.getD i ⟨∅, []⟩ = n[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem chainToRT_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) :
    AR.chainToRT (n.drop i) K = .node (cbag n i) (cjunk n i ++ succL n K i) := by
  have hd : n.drop i = n[i] :: n.drop (i + 1) := List.drop_eq_getElem_cons hi
  unfold cbag cjunk succL
  rw [getD_chain hi, hd]
  by_cases h : i + 1 < n.length
  · rw [if_pos h]
    cases hdr : n.drop (i + 1) with
    | nil =>
      have : (n.drop (i + 1)).length = n.length - (i + 1) := List.length_drop
      rw [hdr] at this
      simp at this; omega
    | cons m r => simp [AR.chainToRT]
  · rw [if_neg h]
    have : n.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [this]
    simp [AR.chainToRT]

theorem succL_of_last {n : List CNode} {K : List RT} {i : ℕ} (h : ¬ (i + 1 < n.length)) : succL n K i = K := by
  simp [succL, h]

theorem succL_of_lt {n : List CNode} {K : List RT} {i : ℕ} (h : i + 1 < n.length) :
    succL n K i = [AR.chainToRT (n.drop (i + 1)) K] := by
  simp [succL, h]

theorem rootBag_chainToRT_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) :
    (AR.chainToRT (n.drop i) K).rootBag = cbag n i := by
  rw [chainToRT_drop n K hi]; rfl

/-! ## local `Conn` facts -/

theorem conn_drop_succ {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length)
    (h : (AR.chainToRT (n.drop i) K).Conn) : (AR.chainToRT (n.drop (i + 1)) K).Conn := by
  rw [chainToRT_drop n K (by omega)] at h
  obtain ⟨h1, -, -⟩ := (RT.conn_node_iff _ _).1 h
  apply h1
  rw [succL_of_lt hi]
  simp

theorem conn_drop {n : List CNode} {K : List RT} (h : (AR.chainToRT n K).Conn) :
    ∀ i, i < n.length → (AR.chainToRT (n.drop i) K).Conn := by
  intro i
  induction i with
  | zero => intro _; simpa using h
  | succ i ih => intro hi; exact conn_drop_succ hi (ih (by omega))

theorem local_facts {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length)
    (h : (AR.chainToRT (n.drop i) K).Conn) :
    (∀ J ∈ cjunk n i, J.Conn) ∧ (∀ K' ∈ succL n K i, K'.Conn) ∧
    (∀ K' ∈ cjunk n i ++ succL n K i, ∀ v ∈ cbag n i, v ∈ K'.verts → v ∈ K'.rootBag) ∧
    (cjunk n i ++ succL n K i).Pairwise
      (fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag n i) := by
  rw [chainToRT_drop n K hi] at h
  obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff _ _).1 h
  refine ⟨fun J hJ => h1 J (List.mem_append_left _ hJ), fun K' hK' => h1 K' (List.mem_append_right _ hK'),
    h2, h3⟩

/-! ## vertices along a chain -/

theorem verts_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) (x : ℕ) :
    x ∈ (AR.chainToRT (n.drop i) K).verts ↔
      x ∈ cbag n i ∨ (∃ J ∈ cjunk n i, x ∈ J.verts) ∨ ∃ K' ∈ succL n K i, x ∈ K'.verts := by
  rw [chainToRT_drop n K hi, RT.verts_node]
  simp only [List.mem_append]
  constructor
  · rintro (h | ⟨k, hk | hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
    · exact Or.inr (Or.inr ⟨k, hk, hx⟩)
  · rintro (h | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, Or.inl hk, hx⟩
    · exact Or.inr ⟨k, Or.inr hk, hx⟩

theorem mem_vertsL {l : List RT} {x : ℕ} : x ∈ RT.vertsL l ↔ ∃ k ∈ l, x ∈ k.verts := RT.mem_vertsL_iff l x

theorem vertsL_succL_lt {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length) (x : ℕ) :
    x ∈ RT.vertsL (succL n K i) ↔
      x ∈ cbag n (i + 1) ∨ x ∈ RT.vertsL (cjunk n (i + 1)) ∨ x ∈ RT.vertsL (succL n K (i + 1)) := by
  rw [succL_of_lt hi, mem_vertsL]
  simp only [List.mem_singleton, exists_eq_left]
  rw [verts_drop n K hi, mem_vertsL, mem_vertsL]

theorem vertsL_sub_verts_chainToRT (r : List CNode) (K : List RT) :
    ∀ x ∈ RT.vertsL K, x ∈ (AR.chainToRT r K).verts := by
  intro x hx
  rw [mem_vertsL] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  cases r with
  | nil =>
    rw [AR.chainToRT, RT.verts_node]
    exact Or.inr ⟨k, hk, hxk⟩
  | cons a r =>
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.verts_node]
      exact Or.inr ⟨k, List.mem_append_right _ hk, hxk⟩
    | cons b r =>
      rw [AR.chainToRT, RT.verts_node]
      exact Or.inr ⟨AR.chainToRT (b :: r) K, List.mem_append_right _ (List.mem_singleton_self _),
        vertsL_sub_verts_chainToRT (b :: r) K x (mem_vertsL.2 ⟨k, hk, hxk⟩)⟩

theorem vertsL_sub_succL {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length) :
    ∀ x ∈ RT.vertsL K, x ∈ RT.vertsL (succL n K i) := by
  intro x hx
  by_cases h : i + 1 < n.length
  · rw [succL_of_lt h, mem_vertsL]
    exact ⟨_, List.mem_singleton_self _, vertsL_sub_verts_chainToRT _ _ x hx⟩
  · rw [succL_of_last h]; exact hx

/-- The `B`-vertices below the `i`-th node are those of the label and of the tail. -/
theorem reg_succ {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S) :
    ∀ d i, n.length = i + 1 + d → ∀ x ∈ RT.vertsL (succL n K i), x ∈ B → x ∈ S ∨ (x ∈ RT.vertsL K) := by
  intro d
  induction d with
  | zero =>
    intro i hi x hx hxB
    rw [succL_of_last (by omega)] at hx
    exact Or.inr hx
  | succ d ih =>
    intro i hi x hx hxB
    have hlt : i + 1 < n.length := by omega
    rw [vertsL_succL_lt hlt] at hx
    rcases hx with hx | hx | hx
    · left
      have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
      have := hbag _ hmem
      have hb : cbag n (i + 1) = n[i + 1].bag := by unfold cbag; rw [getD_chain hlt]
      rw [hb] at hx
      rw [← this]; exact Finset.mem_inter.2 ⟨hx, hxB⟩
    · left
      have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
      have hj' : cjunk n (i + 1) = n[i + 1].junk := by unfold cjunk; rw [getD_chain hlt]
      rw [hj', mem_vertsL] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hjunk _ hmem J hJ (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
    · exact ih (i + 1) (by omega) x hx hxB

theorem reg_verts {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S)
    {i : ℕ} (hi : i < n.length) : ∀ x ∈ RT.vertsL (succL n K i), x ∈ B → x ∈ S ∨ (x ∈ RT.vertsL K) :=
  reg_succ hbag hjunk (n.length - (i + 1)) i (by omega)

/-! ## the generic step for a merged node -/

theorem conn_merged_node {B Ua Ub S XA XB : Finset ℕ} {ci cj NM : List RT}
    (hU : Ua ∩ Ub = B) (hXA : XA ⊆ Ua) (hXB : XB ⊆ Ub) (hAB : XA ∩ B = S) (hBB : XB ∩ B = S)
    (hciC : ∀ J ∈ ci, J.Conn) (hciV : ∀ J ∈ ci, J.verts ⊆ Ua) (hciB : ∀ J ∈ ci, J.verts ∩ B ⊆ S)
    (hciR : ∀ J ∈ ci, ∀ v ∈ XA, v ∈ J.verts → v ∈ J.rootBag)
    (hciP : ci.Pairwise (fun J1 J2 => ∀ v, v ∈ J1.verts → v ∈ J2.verts → v ∈ XA))
    (hcjC : ∀ J ∈ cj, J.Conn) (hcjV : ∀ J ∈ cj, J.verts ⊆ Ub) (hcjB : ∀ J ∈ cj, J.verts ∩ B ⊆ S)
    (hcjR : ∀ J ∈ cj, ∀ v ∈ XB, v ∈ J.verts → v ∈ J.rootBag)
    (hcjP : cj.Pairwise (fun J1 J2 => ∀ v, v ∈ J1.verts → v ∈ J2.verts → v ∈ XB))
    (hNC : ∀ K ∈ NM, K.Conn)
    (hNA1 : ∀ K ∈ NM, ∀ v ∈ XA, v ∈ K.verts → v ∈ K.rootBag)
    (hNB1 : ∀ K ∈ NM, ∀ v ∈ XB, v ∈ K.verts → v ∈ K.rootBag)
    (hNA2 : ∀ J ∈ ci, ∀ K ∈ NM, ∀ v, v ∈ J.verts → v ∈ K.verts → v ∈ XA)
    (hNB2 : ∀ J ∈ cj, ∀ K ∈ NM, ∀ v, v ∈ J.verts → v ∈ K.verts → v ∈ XB)
    (hNP : NM.Pairwise (fun K1 K2 => ∀ v, v ∈ K1.verts → v ∈ K2.verts → v ∈ XA ∪ XB)) :
    (RT.node (XA ∪ XB) (ci ++ cj ++ NM)).Conn := by
  have hSA : S ⊆ XA := by rw [← hAB]; exact Finset.inter_subset_left
  have hSB : S ⊆ XB := by rw [← hBB]; exact Finset.inter_subset_left
  rw [RT.conn_node_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases List.mem_append.1 hK with hK | hK
    · rcases List.mem_append.1 hK with hK | hK
      · exact hciC K hK
      · exact hcjC K hK
    · exact hNC K hK
  · intro K hK v hv hvK
    rcases List.mem_append.1 hK with hK | hK
    · rcases List.mem_append.1 hK with hK | hK
      · -- junk of the A side
        rcases Finset.mem_union.1 hv with hv | hv
        · exact hciR K hK v hv hvK
        · have hvB : v ∈ B := by
            rw [← hU]; exact Finset.mem_inter.2 ⟨hciV K hK hvK, hXB hv⟩
          have : v ∈ S := by rw [← hBB]; exact Finset.mem_inter.2 ⟨hv, hvB⟩
          exact hciR K hK v (hSA this) hvK
      · rcases Finset.mem_union.1 hv with hv | hv
        · have hvB : v ∈ B := by
            rw [← hU]; exact Finset.mem_inter.2 ⟨hXA hv, hcjV K hK hvK⟩
          have : v ∈ S := by rw [← hAB]; exact Finset.mem_inter.2 ⟨hv, hvB⟩
          exact hcjR K hK v (hSB this) hvK
        · exact hcjR K hK v hv hvK
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact hNA1 K hK v hv hvK
      · exact hNB1 K hK v hv hvK
  · rw [List.pairwise_append]
    refine ⟨?_, hNP, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hciP.imp (fun {a b} h v h1 h2 => Finset.mem_union_left _ (h v h1 h2)),
        hcjP.imp (fun {a b} h v h1 h2 => Finset.mem_union_right _ (h v h1 h2)), ?_⟩
      intro J1 hJ1 J2 hJ2 v hv1 hv2
      have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨hciV J1 hJ1 hv1, hcjV J2 hJ2 hv2⟩
      exact Finset.mem_union_left _ (hSA (hciB J1 hJ1 (Finset.mem_inter.2 ⟨hv1, hvB⟩)))
    · intro J hJ K hK v hvJ hvK
      rcases List.mem_append.1 hJ with hJ | hJ
      · exact Finset.mem_union_left _ (hNA2 J hJ K hK v hvJ hvK)
      · exact Finset.mem_union_right _ (hNB2 J hJ K hK v hvJ hvK)

/-! ## aligned lists -/

theorem F3.mem_mid {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ m ∈ ms, ∃ a ∈ as, ∃ b ∈ bs, P m a b
  | [], [], [], _, m, hm => by simp at hm
  | m0 :: ms, a0 :: as, b0 :: bs, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨a0, by simp, b0, by simp, h.1⟩
    · obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid h.2 m hm
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

theorem F3.mem_left {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ a ∈ as, ∃ m ∈ ms, ∃ b ∈ bs, P m a b
  | [], [], [], _, a, ha => by simp at ha
  | m0 :: ms, a0 :: as, b0 :: bs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨m0, by simp, b0, by simp, h.1⟩
    · obtain ⟨m, hm, b, hb, hP⟩ := F3.mem_left h.2 a ha
      exact ⟨m, List.mem_cons_of_mem _ hm, b, List.mem_cons_of_mem _ hb, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

theorem F3.mem_right {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ b ∈ bs, ∃ m ∈ ms, ∃ a ∈ as, P m a b
  | [], [], [], _, b, hb => by simp at hb
  | m0 :: ms, a0 :: as, b0 :: bs, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨m0, by simp, a0, by simp, h.1⟩
    · obtain ⟨m, hm, a, ha, hP⟩ := F3.mem_right h.2 b hb
      exact ⟨m, List.mem_cons_of_mem _ hm, a, List.mem_cons_of_mem _ ha, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

/-- Pairwise relations transfer along aligned lists. -/
theorem F3.pairwise {α β γ : Type} {P : α → β → γ → Prop} {RA : β → β → Prop} {RB : γ → γ → Prop}
    {R : α → α → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs →
      (∀ m1 ∈ ms, ∀ a1 ∈ as, ∀ b1 ∈ bs, ∀ m2 ∈ ms, ∀ a2 ∈ as, ∀ b2 ∈ bs,
        P m1 a1 b1 → P m2 a2 b2 → RA a1 a2 → RB b1 b2 → R m1 m2) →
      as.Pairwise RA → bs.Pairwise RB → ms.Pairwise R
  | [], [], [], _, _, _, _ => List.Pairwise.nil
  | m0 :: ms, a0 :: as, b0 :: bs, h, hstep, hA, hB => by
    rw [List.pairwise_cons] at hA hB ⊢
    refine ⟨fun m hm => ?_, F3.pairwise h.2 ?_ hA.2 hB.2⟩
    · obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid h.2 m hm
      exact hstep m0 (by simp) a0 (by simp) b0 (by simp) m (List.mem_cons_of_mem _ hm)
        a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h.1 hP (hA.1 a ha) (hB.1 b hb)
    · intro m1 hm1 a1 ha1 b1 hb1 m2 hm2 a2 ha2 b2 hb2
      exact hstep m1 (List.mem_cons_of_mem _ hm1) a1 (List.mem_cons_of_mem _ ha1) b1 (List.mem_cons_of_mem _ hb1)
        m2 (List.mem_cons_of_mem _ hm2) a2 (List.mem_cons_of_mem _ ha2) b2 (List.mem_cons_of_mem _ hb2)
  | [], [], _ :: _, h, _, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _, _ => absurd h (by simp [F3])

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeSide` -/

section

/-!
# One side of a merged chain (C3)

`PA n K i b` is the set of vertices below and at the `i`-th node of the chain `n` with tail `K` (the junk of the
node itself only if `b`).  The *side lemmas* describe how it changes when the merged path moves from the `i`-th to
the `i'`-th node of this side (`i' = i` or `i' = i + 1`); they are used for both sides of the merge.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- The vertices at and below the `i`-th node (the junk of the node itself only if `b`). -/
def PA (n : List CNode) (K : List RT) (i : ℕ) (b : Bool) : Finset ℕ :=
  cbag n i ∪ (if b then RT.vertsL (cjunk n i) else ∅) ∪ RT.vertsL (succL n K i)

theorem mem_PA {n : List CNode} {K : List RT} {i : ℕ} {b : Bool} {x : ℕ} :
    x ∈ PA n K i b ↔ x ∈ cbag n i ∨ (b = true ∧ x ∈ RT.vertsL (cjunk n i)) ∨ x ∈ RT.vertsL (succL n K i) := by
  unfold PA
  cases b <;> simp [or_assoc]

/-- Moving to the same or the next node. -/
theorem PA_same {n : List CNode} {K : List RT} {i : ℕ} :
    PA n K i false = cbag n i ∪ RT.vertsL (succL n K i) := by
  unfold PA; simp

theorem PA_next {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length) :
    PA n K (i + 1) true = RT.vertsL (succL n K i) := by
  ext x
  rw [mem_PA, vertsL_succL_lt hi]
  simp [or_assoc]

/-- The relation between the sets at `i` and at `i'` ∈ {i, i+1}. -/
theorem PA_step {n : List CNode} {K : List RT} {i i' : ℕ} (hi' : i' < n.length) (h : i' = i ∨ i' = i + 1) (b : Bool) :
    PA n K i b = cbag n i ∪ (if b then RT.vertsL (cjunk n i) else ∅) ∪ PA n K i' (decide (i ≠ i')) := by
  rcases h with rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false]
    rw [PA_same]
    unfold PA
    ext x; simp only [Finset.mem_union]; try tauto
  · have : decide (i ≠ i + 1) = true := by simp
    rw [this, PA_next hi']
    unfold PA
    ext x; simp only [Finset.mem_union]; try tauto

theorem PA_sub_step {n : List CNode} {K : List RT} {i i' : ℕ} (hi' : i' < n.length) (h : i' = i ∨ i' = i + 1) :
    ∀ x ∈ PA n K i' (decide (i ≠ i')), x ∈ cbag n i ∨ x ∈ RT.vertsL (succL n K i) := by
  intro x hx
  rcases h with rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false] at hx
    rw [PA_same] at hx
    exact Finset.mem_union.1 hx
  · have : decide (i ≠ i + 1) = true := by simp
    rw [this, PA_next hi'] at hx
    exact Or.inr hx

/-- Facts of one side used at a merged node. -/
theorem side_conn {n : List CNode} {K : List RT} {i i' : ℕ} (hi : i < n.length) (hi' : i' < n.length)
    (h : i' = i ∨ i' = i + 1)
    (hAr : ∀ K' ∈ cjunk n i ++ succL n K i, ∀ v ∈ cbag n i, v ∈ K'.verts → v ∈ K'.rootBag)
    (hAp : (cjunk n i ++ succL n K i).Pairwise
      (fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag n i)) :
    (∀ v ∈ cbag n i, v ∈ PA n K i' (decide (i ≠ i')) → v ∈ cbag n i') ∧
    (∀ J ∈ cjunk n i, ∀ v ∈ J.verts, v ∈ PA n K i' (decide (i ≠ i')) → v ∈ cbag n i) := by
  constructor
  · intro v hv hvP
    rcases h with rfl | rfl
    · exact hv
    · have : decide (i ≠ i + 1) = true := by simp
      rw [this, PA_next hi', mem_vertsL] at hvP
      obtain ⟨K', hK', hvK⟩ := hvP
      have := hAr K' (List.mem_append_right _ hK') v hv hvK
      rw [succL_of_lt hi', List.mem_singleton] at hK'
      subst hK'
      rw [rootBag_chainToRT_drop n K hi'] at this
      exact this
  · intro J hJ v hvJ hvP
    rcases PA_sub_step hi' h v hvP with h1 | h1
    · exact h1
    · rw [mem_vertsL] at h1
      obtain ⟨K', hK', hvK⟩ := h1
      rw [List.pairwise_append] at hAp
      exact hAp.2.2 J hJ K' hK' v hvJ hvK

/-- Coverage: what is below the `i`-th node is covered by what is at the `i'`-th. -/
theorem side_bags {n : List CNode} {K : List RT} {i i' : ℕ} (hi : i < n.length) (hi' : i' < n.length)
    (h : i' = i ∨ i' = i + 1) :
    ∀ K' ∈ succL n K i, ∀ X ∈ K'.bags,
      X = cbag n i' ∨ ((decide (i ≠ i') = true) ∧ ∃ J ∈ cjunk n i', X ∈ J.bags) ∨ ∃ K'' ∈ succL n K i', X ∈ K''.bags := by
  intro K' hK' X hX
  rcases h with rfl | rfl
  · right; right; exact ⟨K', hK', hX⟩
  · rw [succL_of_lt hi', List.mem_singleton] at hK'
    subst hK'
    rw [chainToRT_drop n K hi', RT.bags_node] at hX
    rcases hX with hX | ⟨J, hJ, hX⟩
    · left; exact hX
    · rcases List.mem_append.1 hJ with hJ | hJ
      · right; left; exact ⟨by simp, J, hJ, hX⟩
      · right; right; exact ⟨J, hJ, hX⟩

/-! ## the `B`-vertices of a side -/

theorem PA_inter_B {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S)
    {i : ℕ} (hi : i < n.length) (b : Bool) :
    ∀ x ∈ PA n K i b, x ∈ B → x ∈ S ∨ x ∈ RT.vertsL K := by
  intro x hx hxB
  rw [mem_PA] at hx
  have hmem : n[i] ∈ n := List.getElem_mem hi
  rcases hx with hx | ⟨-, hx⟩ | hx
  · left
    have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
    rw [hb] at hx
    rw [← hbag _ hmem]; exact Finset.mem_inter.2 ⟨hx, hxB⟩
  · left
    have hj' : cjunk n i = n[i].junk := by unfold cjunk; rw [getD_chain hi]
    rw [hj', mem_vertsL] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    exact hjunk _ hmem J hJ (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
  · exact reg_verts hbag hjunk hi x hx hxB

theorem S_sub_PA {n : List CNode} {K : List RT} {B S : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ∩ B = S)
    {i : ℕ} (hi : i < n.length) (b : Bool) : S ⊆ PA n K i b := by
  intro x hx
  rw [mem_PA]
  left
  have hmem : n[i] ∈ n := List.getElem_mem hi
  have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
  rw [hb]
  have := hbag _ hmem
  rw [← this] at hx
  exact (Finset.mem_inter.1 hx).1

theorem vertsL_sub_PA {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length) (b : Bool) :
    ∀ x ∈ RT.vertsL K, x ∈ PA n K i b := by
  intro x hx
  rw [mem_PA]
  exact Or.inr (Or.inr (vertsL_sub_succL hi x hx))

theorem succL_verts_sub {n : List CNode} {K : List RT} {U : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ⊆ U)
    (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ⊆ U) (hK : ∀ K' ∈ K, K'.verts ⊆ U) :
    ∀ d i, n.length = i + 1 + d → ∀ x ∈ RT.vertsL (succL n K i), x ∈ U := by
  intro d
  induction d with
  | zero =>
    intro i hi x hx
    rw [succL_of_last (by omega), mem_vertsL] at hx
    obtain ⟨K', hK', hxK⟩ := hx
    exact hK K' hK' hxK
  | succ d ih =>
    intro i hi x hx
    have hlt : i + 1 < n.length := by omega
    rw [vertsL_succL_lt hlt] at hx
    have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
    rcases hx with hx | hx | hx
    · have hb : cbag n (i + 1) = n[i + 1].bag := by unfold cbag; rw [getD_chain hlt]
      rw [hb] at hx
      exact hbag _ hmem hx
    · have hj' : cjunk n (i + 1) = n[i + 1].junk := by unfold cjunk; rw [getD_chain hlt]
      rw [hj', mem_vertsL] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hjunk _ hmem J hJ hxJ
    · exact ih (i + 1) (by omega) x hx

theorem PA_sub_U {n : List CNode} {K : List RT} {U : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ⊆ U)
    (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ⊆ U) (hK : ∀ K' ∈ K, K'.verts ⊆ U) {i : ℕ} (hi : i < n.length)
    (b : Bool) : PA n K i b ⊆ U := by
  intro x hx
  have hmem : n[i] ∈ n := List.getElem_mem hi
  rw [mem_PA] at hx
  rcases hx with hx | ⟨-, hx⟩ | hx
  · have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
    rw [hb] at hx; exact hbag _ hmem hx
  · have hj' : cjunk n i = n[i].junk := by unfold cjunk; rw [getD_chain hi]
    rw [hj', mem_vertsL] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    exact hjunk _ hmem J hJ hxJ
  · exact succL_verts_sub hbag hjunk hK (n.length - (i + 1)) i (by omega) x hx

theorem cbag_mem {n : List CNode} {i : ℕ} (hi : i < n.length) : cbag n i = n[i].bag := by
  unfold cbag; rw [getD_chain hi]

theorem cjunk_mem {n : List CNode} {i : ℕ} (hi : i < n.length) : cjunk n i = n[i].junk := by
  unfold cjunk; rw [getD_chain hi]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeConn` -/

section

/-!
# `Conn` of a merged chain (C3)

The interface `MergeI KM KA KB` says that the tree `KM` is a merge of `KA` and `KB`: it is connected, its vertices and
root bag are the unions, and every bag of `KA`, `KB` is contained in a bag of `KM`.  `MergeCtx` collects the
hypotheses on the two chains and the merged kid trees; `chain_claim` proves the interface for the merged chain by
induction along the lattice path.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

structure MergeI (KM KA KB : RT) : Prop where
  conn : KM.Conn
  verts : KM.verts = KA.verts ∪ KB.verts
  root : KM.rootBag = KA.rootBag ∪ KB.rootBag
  bagsA : ∀ X ∈ KA.bags, ∃ Y ∈ KM.bags, X ⊆ Y
  bagsB : ∀ X ∈ KB.bags, ∃ Y ∈ KM.bags, X ⊆ Y

structure MergeCtx (B Ua Ub S : Finset ℕ) (nA nB : List CNode) (kAT kBT kMT : List RT) : Prop where
  hU : Ua ∩ Ub = B
  Abag : ∀ x ∈ nA, x.bag ⊆ Ua ∧ x.bag ∩ B = S
  Bbag : ∀ x ∈ nB, x.bag ⊆ Ub ∧ x.bag ∩ B = S
  Ajunk : ∀ x ∈ nA, ∀ J ∈ x.junk, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S
  Bjunk : ∀ x ∈ nB, ∀ J ∈ x.junk, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S
  Akid : ∀ K ∈ kAT, K.verts ⊆ Ua
  Bkid : ∀ K ∈ kBT, K.verts ⊆ Ub
  Aconn : (AR.chainToRT nA kAT).Conn
  Bconn : (AR.chainToRT nB kBT).Conn
  kids : F3 (fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B) kMT kAT kBT

/-! ## small helpers -/

theorem sub_ite {α : Type} (b : Bool) (l : List α) : (if b = true then l else []).Sublist l := by
  cases b <;> simp

theorem mem_vertsL_ite (b : Bool) (l : List RT) (x : ℕ) :
    x ∈ RT.vertsL (if b = true then l else []) ↔ b = true ∧ x ∈ RT.vertsL l := by
  cases b <;> simp [RT.mem_vertsL_iff]

theorem vertsL_kids {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) (x : ℕ) :
    x ∈ RT.vertsL kMT ↔ x ∈ RT.vertsL kAT ∨ x ∈ RT.vertsL kBT := by
  rw [mem_vertsL, mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨K, hK, hx⟩
    obtain ⟨a, ha, b, hb, hI, _⟩ := F3.mem_mid ctx.kids K hK
    rw [hI.verts] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl ⟨a, ha, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  · rintro (⟨a, ha, hx⟩ | ⟨b, hb, hx⟩)
    · obtain ⟨m, hm, b, hb, hI, _⟩ := F3.mem_left ctx.kids a ha
      exact ⟨m, hm, by rw [hI.verts]; exact Finset.mem_union_left _ hx⟩
    · obtain ⟨m, hm, a, ha, hI, _⟩ := F3.mem_right ctx.kids b hb
      exact ⟨m, hm, by rw [hI.verts]; exact Finset.mem_union_right _ hx⟩

theorem kids_agree {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) (x : ℕ) (hx : x ∈ B) :
    x ∈ RT.vertsL kAT ↔ x ∈ RT.vertsL kBT := by
  rw [mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨a, ha, hxa⟩
    obtain ⟨m, hm, b, hb, hI, hag⟩ := F3.mem_left ctx.kids a ha
    have : x ∈ a.verts ∩ B := Finset.mem_inter.2 ⟨hxa, hx⟩
    rw [hag] at this
    exact ⟨b, hb, (Finset.mem_inter.1 this).1⟩
  · rintro ⟨b, hb, hxb⟩
    obtain ⟨m, hm, a, ha, hI, hag⟩ := F3.mem_right ctx.kids b hb
    have : x ∈ b.verts ∩ B := Finset.mem_inter.2 ⟨hxb, hx⟩
    rw [← hag] at this
    exact ⟨a, ha, (Finset.mem_inter.1 this).1⟩

/-- A `B`-vertex below a node on one side is below (the same-indexed node of) the other. -/
theorem PA_cross {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ} (hi : i < nA.length) (hj : j < nB.length)
    (b1 b2 : Bool) : ∀ x ∈ B, x ∈ PA nB kBT j b2 → x ∈ PA nA kAT i b1 := by
  intro x hxB hx
  rcases PA_inter_B (fun x hx => (ctx.Bbag x hx).2) (fun x hx J hJ => (ctx.Bjunk x hx J hJ).2) hj b2 x hx hxB with h | h
  · exact S_sub_PA (fun x hx => (ctx.Abag x hx).2) hi b1 h
  · exact vertsL_sub_PA hi b1 x ((kids_agree ctx x hxB).2 h)

theorem PB_cross {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ} (hi : i < nA.length) (hj : j < nB.length)
    (b1 b2 : Bool) : ∀ x ∈ B, x ∈ PA nA kAT i b1 → x ∈ PA nB kBT j b2 := by
  intro x hxB hx
  rcases PA_inter_B (fun x hx => (ctx.Abag x hx).2) (fun x hx J hJ => (ctx.Ajunk x hx J hJ).2) hi b1 x hx hxB with h | h
  · exact S_sub_PA (fun x hx => (ctx.Bbag x hx).2) hj b2 h
  · exact vertsL_sub_PA hj b2 x ((kids_agree ctx x hxB).1 h)

theorem mem_vertsL_append {l1 l2 : List RT} {x : ℕ} :
    x ∈ RT.vertsL (l1 ++ l2) ↔ x ∈ RT.vertsL l1 ∨ x ∈ RT.vertsL l2 := by
  rw [mem_vertsL, mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨k, hk, hx⟩
    rcases List.mem_append.1 hk with hk | hk
    · exact Or.inl ⟨k, hk, hx⟩
    · exact Or.inr ⟨k, hk, hx⟩
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact ⟨k, List.mem_append_left _ hk, hx⟩
    · exact ⟨k, List.mem_append_right _ hk, hx⟩

theorem kid_verts_A {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) {m a b : RT} (hI : MergeI m a b)
    (hag : a.verts ∩ B = b.verts ∩ B) (hbU : b.verts ⊆ Ub) {v : ℕ} (hv : v ∈ Ua) (hvm : v ∈ m.verts) :
    v ∈ a.verts := by
  rw [hI.verts] at hvm
  rcases Finset.mem_union.1 hvm with h | h
  · exact h
  · have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨hv, hbU h⟩
    have : v ∈ b.verts ∩ B := Finset.mem_inter.2 ⟨h, hvB⟩
    rw [← hag] at this
    exact (Finset.mem_inter.1 this).1

theorem kid_verts_B {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) {m a b : RT} (hI : MergeI m a b)
    (hag : a.verts ∩ B = b.verts ∩ B) (haU : a.verts ⊆ Ua) {v : ℕ} (hv : v ∈ Ub) (hvm : v ∈ m.verts) :
    v ∈ b.verts := by
  rw [hI.verts] at hvm
  rcases Finset.mem_union.1 hvm with h | h
  · have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨haU h, hv⟩
    have : v ∈ a.verts ∩ B := Finset.mem_inter.2 ⟨h, hvB⟩
    rw [hag] at this
    exact (Finset.mem_inter.1 this).1
  · exact h

/-- The last node of a merged chain. -/
theorem claim_last {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ}
    (hi : i < nA.length) (hj : j < nB.length) (hil : ¬ (i + 1 < nA.length)) (hjl : ¬ (j + 1 < nB.length))
    (b1 b2 : Bool) {T : RT}
    (hT : T = RT.node (cbag nA i ∪ cbag nB j)
        ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ kMT)) :
    T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
    (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i b1 ∨ x ∈ PA nB kBT j b2) ∧
    (∀ X, (X = cbag nA i ∨ (b1 = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨ ∃ K ∈ succL nA kAT i, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) ∧
    (∀ X, (X = cbag nB j ∨ (b2 = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨ ∃ K ∈ succL nB kBT j, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) := by
  subst hT
  obtain ⟨hAc, hAk, hAr, hAp⟩ := local_facts hi (conn_drop ctx.Aconn i hi)
  obtain ⟨hBc, hBk, hBr, hBp⟩ := local_facts hj (conn_drop ctx.Bconn j hj)
  have hsA : succL nA kAT i = kAT := succL_of_last hil
  have hsB : succL nB kBT j = kBT := succL_of_last hjl
  rw [hsA] at hAk hAr hAp
  rw [hsB] at hBk hBr hBp
  have hmA : nA[i] ∈ nA := List.getElem_mem hi
  have hmB : nB[j] ∈ nB := List.getElem_mem hj
  have hXA : cbag nA i ⊆ Ua := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).1
  have hAB : cbag nA i ∩ B = S := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).2
  have hXB : cbag nB j ⊆ Ub := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).1
  have hBB : cbag nB j ∩ B = S := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).2
  have hjA : ∀ J ∈ cjunk nA i, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hi]; exact fun J hJ => ctx.Ajunk _ hmA J hJ
  have hjB : ∀ J ∈ cjunk nB j, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hj]; exact fun J hJ => ctx.Bjunk _ hmB J hJ
  have hcisub : (if b1 = true then cjunk nA i else []).Sublist (cjunk nA i) := sub_ite b1 _
  have hcjsub : (if b2 = true then cjunk nB j else []).Sublist (cjunk nB j) := sub_ite b2 _
  have hSA : S ⊆ cbag nA i := by rw [← hAB]; exact Finset.inter_subset_left
  have hSB : S ⊆ cbag nB j := by rw [← hBB]; exact Finset.inter_subset_left
  have hconn : (RT.node (cbag nA i ∪ cbag nB j)
      ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ kMT)).Conn := by
    apply conn_merged_node (B := B) (Ua := Ua) (Ub := Ub) (S := S) ctx.hU hXA hXB hAB hBB
    · exact fun J hJ => hAc J (hcisub.subset hJ)
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).1
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).2
    · exact fun J hJ => hAr J (List.mem_append_left _ (hcisub.subset hJ))
    · exact List.Pairwise.sublist hcisub (List.pairwise_append.1 hAp).1
    · exact fun J hJ => hBc J (hcjsub.subset hJ)
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).1
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).2
    · exact fun J hJ => hBr J (List.mem_append_left _ (hcjsub.subset hJ))
    · exact List.Pairwise.sublist hcjsub (List.pairwise_append.1 hBp).1
    · -- successors are connected
      intro K hK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      exact hP.1.conn
    · intro K hK v hv hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hva := kid_verts_A ctx.hU hP.1 hP.2 (ctx.Bkid b hb) (hXA hv) hvK
      have := hAr a (List.mem_append_right _ ha) v hv hva
      rw [hP.1.root]; exact Finset.mem_union_left _ this
    · intro K hK v hv hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hvb := kid_verts_B ctx.hU hP.1 hP.2 (ctx.Akid a ha) (hXB hv) hvK
      have := hBr b (List.mem_append_right _ hb) v hv hvb
      rw [hP.1.root]; exact Finset.mem_union_right _ this
    · intro J hJ K hK v hvJ hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hJ' := hcisub.subset hJ
      by_cases hvUa : v ∈ Ua
      · have hva := kid_verts_A ctx.hU hP.1 hP.2 (ctx.Bkid b hb) hvUa hvK
        exact (List.pairwise_append.1 hAp).2.2 J hJ' a ha v hvJ hva
      · exact absurd ((hjA J hJ').1 hvJ) hvUa
    · intro J hJ K hK v hvJ hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hJ' := hcjsub.subset hJ
      have hvUb := (hjB J hJ').1 hvJ
      have hvb := kid_verts_B ctx.hU hP.1 hP.2 (ctx.Akid a ha) hvUb hvK
      exact (List.pairwise_append.1 hBp).2.2 J hJ' b hb v hvJ hvb
    · -- pairwise successors
      apply F3.pairwise (P := fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B)
        (RA := fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag nA i)
        (RB := fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag nB j) ctx.kids _
        (List.pairwise_append.1 hAp).2.1 (List.pairwise_append.1 hBp).2.1
      intro m1 hm1 a1 ha1 b1 hb1 m2 hm2 a2 ha2 b2 hb2 P1 P2 R1 R2 v hv1 hv2
      have hs1 : v ∈ Ua ∨ v ∈ Ub := by
        rw [P1.1.verts] at hv1
        rcases Finset.mem_union.1 hv1 with h | h
        · exact Or.inl (ctx.Akid a1 ha1 h)
        · exact Or.inr (ctx.Bkid b1 hb1 h)
      rcases hs1 with hUa | hUb
      · have h1 := kid_verts_A ctx.hU P1.1 P1.2 (ctx.Bkid b1 hb1) hUa hv1
        have h2 := kid_verts_A ctx.hU P2.1 P2.2 (ctx.Bkid b2 hb2) hUa hv2
        exact Finset.mem_union_left _ (R1 v h1 h2)
      · have h1 := kid_verts_B ctx.hU P1.1 P1.2 (ctx.Akid a1 ha1) hUb hv1
        have h2 := kid_verts_B ctx.hU P2.1 P2.2 (ctx.Akid a2 ha2) hUb hv2
        exact Finset.mem_union_right _ (R2 v h1 h2)
  refine ⟨hconn, rfl, ?_, ?_, ?_⟩
  · intro x
    rw [RT.verts_node, ← mem_vertsL, mem_vertsL_append, mem_vertsL_append, mem_vertsL_ite, mem_vertsL_ite,
      vertsL_kids ctx, mem_PA, mem_PA, hsA, hsB]
    simp only [Finset.mem_union]
    tauto
  · intro X hX
    rcases hX with hX | ⟨hb1, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_left
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb1, if_true, List.mem_append]
      exact Or.inl (Or.inl hJ)
    · rw [hsA] at hK
      obtain ⟨m, hm, b, hb, hP⟩ := F3.mem_left ctx.kids K hK
      obtain ⟨Y, hY, hXY⟩ := hP.1.bagsA X hX
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨m, List.mem_append_right _ hm, hY⟩), hXY⟩
  · intro X hX
    rcases hX with hX | ⟨hb2, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_right
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb2, if_true, List.mem_append]
      exact Or.inl (Or.inr hJ)
    · rw [hsB] at hK
      obtain ⟨m, hm, a, ha, hP⟩ := F3.mem_right ctx.kids K hK
      obtain ⟨Y, hY, hXY⟩ := hP.1.bagsB X hX
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨m, List.mem_append_right _ hm, hY⟩), hXY⟩

theorem mem_ite_empty (b : Bool) (s : Finset ℕ) (x : ℕ) : x ∈ (if b = true then s else ∅) ↔ b = true ∧ x ∈ s := by
  cases b <;> simp

theorem logic_step (p1 p2 q1 q2 a b : Prop) :
    ((p1 ∨ p2) ∨ (q1 ∨ q2) ∨ a ∨ b) ↔ (((p1 ∨ q1) ∨ a) ∨ ((p2 ∨ q2) ∨ b)) := by tauto

/-- An inner node of a merged chain. -/
theorem claim_step {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j i' j' : ℕ}
    (hi : i < nA.length) (hj : j < nB.length) (hi' : i' < nA.length) (hj' : j' < nB.length)
    (hst : LStep (i, j) (i', j')) (b1 b2 : Bool) {T T' : RT}
    (hC' : T'.Conn) (hR' : T'.rootBag = cbag nA i' ∪ cbag nB j')
    (hV' : ∀ x, x ∈ T'.verts ↔ x ∈ PA nA kAT i' (decide (i ≠ i')) ∨ x ∈ PA nB kBT j' (decide (j ≠ j')))
    (hCA' : ∀ X, (X = cbag nA i' ∨ (decide (i ≠ i') = true ∧ ∃ J ∈ cjunk nA i', X ∈ J.bags) ∨
      ∃ K ∈ succL nA kAT i', X ∈ K.bags) → ∃ Y ∈ T'.bags, X ⊆ Y)
    (hCB' : ∀ X, (X = cbag nB j' ∨ (decide (j ≠ j') = true ∧ ∃ J ∈ cjunk nB j', X ∈ J.bags) ∨
      ∃ K ∈ succL nB kBT j', X ∈ K.bags) → ∃ Y ∈ T'.bags, X ⊆ Y)
    (hT : T = RT.node (cbag nA i ∪ cbag nB j)
        ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ [T'])) :
    T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
    (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i b1 ∨ x ∈ PA nB kBT j b2) ∧
    (∀ X, (X = cbag nA i ∨ (b1 = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨ ∃ K ∈ succL nA kAT i, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) ∧
    (∀ X, (X = cbag nB j ∨ (b2 = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨ ∃ K ∈ succL nB kBT j, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) := by
  subst hT
  have hAi : i' = i ∨ i' = i + 1 := by
    rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only at h1 <;> omega
  have hBj : j' = j ∨ j' = j + 1 := by
    rcases hst with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp only at h2 <;> omega
  obtain ⟨hAc, hAk, hAr, hAp⟩ := local_facts hi (conn_drop ctx.Aconn i hi)
  obtain ⟨hBc, hBk, hBr, hBp⟩ := local_facts hj (conn_drop ctx.Bconn j hj)
  obtain ⟨hSA1, hSA2⟩ := side_conn hi hi' hAi hAr hAp
  obtain ⟨hSB1, hSB2⟩ := side_conn hj hj' hBj hBr hBp
  have hmA : nA[i] ∈ nA := List.getElem_mem hi
  have hmB : nB[j] ∈ nB := List.getElem_mem hj
  have hXA : cbag nA i ⊆ Ua := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).1
  have hAB : cbag nA i ∩ B = S := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).2
  have hXB : cbag nB j ⊆ Ub := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).1
  have hBB : cbag nB j ∩ B = S := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).2
  have hjA : ∀ J ∈ cjunk nA i, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hi]; exact fun J hJ => ctx.Ajunk _ hmA J hJ
  have hjB : ∀ J ∈ cjunk nB j, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hj]; exact fun J hJ => ctx.Bjunk _ hmB J hJ
  have hcisub : (if b1 = true then cjunk nA i else []).Sublist (cjunk nA i) := sub_ite b1 _
  have hcjsub : (if b2 = true then cjunk nB j else []).Sublist (cjunk nB j) := sub_ite b2 _
  have hPAsub : PA nA kAT i' (decide (i ≠ i')) ⊆ Ua :=
    PA_sub_U (fun x hx => (ctx.Abag x hx).1) (fun x hx J hJ => (ctx.Ajunk x hx J hJ).1) ctx.Akid hi' _
  have hPBsub : PA nB kBT j' (decide (j ≠ j')) ⊆ Ub :=
    PA_sub_U (fun x hx => (ctx.Bbag x hx).1) (fun x hx J hJ => (ctx.Bjunk x hx J hJ).1) ctx.Bkid hj' _
  -- a vertex of `T'` in `Ua` lies in the `A`-part, one in `Ub` lies in the `B`-part
  have hToA : ∀ v ∈ Ua, v ∈ T'.verts → v ∈ PA nA kAT i' (decide (i ≠ i')) := by
    intro v hv hvT
    rcases (hV' v).1 hvT with h | h
    · exact h
    · have hvB : v ∈ B := by rw [← ctx.hU]; exact Finset.mem_inter.2 ⟨hv, hPBsub h⟩
      exact PA_cross ctx hi' hj' _ _ v hvB h
  have hToB : ∀ v ∈ Ub, v ∈ T'.verts → v ∈ PA nB kBT j' (decide (j ≠ j')) := by
    intro v hv hvT
    rcases (hV' v).1 hvT with h | h
    · have hvB : v ∈ B := by rw [← ctx.hU]; exact Finset.mem_inter.2 ⟨hPAsub h, hv⟩
      exact PB_cross ctx hi' hj' _ _ v hvB h
    · exact h
  have hconn : (RT.node (cbag nA i ∪ cbag nB j)
      ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ [T'])).Conn := by
    apply conn_merged_node (B := B) (Ua := Ua) (Ub := Ub) (S := S) ctx.hU hXA hXB hAB hBB
    · exact fun J hJ => hAc J (hcisub.subset hJ)
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).1
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).2
    · exact fun J hJ => hAr J (List.mem_append_left _ (hcisub.subset hJ))
    · exact List.Pairwise.sublist hcisub (List.pairwise_append.1 hAp).1
    · exact fun J hJ => hBc J (hcjsub.subset hJ)
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).1
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).2
    · exact fun J hJ => hBr J (List.mem_append_left _ (hcjsub.subset hJ))
    · exact List.Pairwise.sublist hcjsub (List.pairwise_append.1 hBp).1
    · intro K hK; rw [List.mem_singleton] at hK; subst hK; exact hC'
    · intro K hK v hv hvK
      rw [List.mem_singleton] at hK; subst hK
      have := hSA1 v hv (hToA v (hXA hv) hvK)
      rw [hR']; exact Finset.mem_union_left _ this
    · intro K hK v hv hvK
      rw [List.mem_singleton] at hK; subst hK
      have := hSB1 v hv (hToB v (hXB hv) hvK)
      rw [hR']; exact Finset.mem_union_right _ this
    · intro J hJ K hK v hvJ hvK
      rw [List.mem_singleton] at hK; subst hK
      have hJ' := hcisub.subset hJ
      exact hSA2 J hJ' v hvJ (hToA v ((hjA J hJ').1 hvJ) hvK)
    · intro J hJ K hK v hvJ hvK
      rw [List.mem_singleton] at hK; subst hK
      have hJ' := hcjsub.subset hJ
      exact hSB2 J hJ' v hvJ (hToB v ((hjB J hJ').1 hvJ) hvK)
    · exact List.pairwise_singleton _ _
  refine ⟨hconn, rfl, ?_, ?_, ?_⟩
  · intro x
    rw [RT.verts_node, ← mem_vertsL, mem_vertsL_append, mem_vertsL_append, mem_vertsL_ite, mem_vertsL_ite,
      PA_step hi' hAi b1, PA_step hj' hBj b2]
    simp only [mem_vertsL, List.mem_singleton, exists_eq_left, Finset.mem_union, mem_ite_empty]
    rw [hV' x]
    exact logic_step _ _ _ _ _ _
  · intro X hX
    rcases hX with hX | ⟨hb1, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_left
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb1, if_true, List.mem_append]
      exact Or.inl (Or.inl hJ)
    · obtain ⟨Y, hY, hXY⟩ := hCA' X (side_bags hi hi' hAi K hK X hX)
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨T', by simp, hY⟩), hXY⟩
  · intro X hX
    rcases hX with hX | ⟨hb2, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_right
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb2, if_true, List.mem_append]
      exact Or.inl (Or.inr hJ)
    · obtain ⟨Y, hY, hXY⟩ := hCB' X (side_bags hj hj' hBj K hK X hX)
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨T', by simp, hY⟩), hXY⟩

/-! ## the induction along the path -/

def nw1 (prev : Option (ℕ × ℕ)) (i : ℕ) : Bool := prev.elim true (fun p => decide (p.1 ≠ i))

def nw2 (prev : Option (ℕ × ℕ)) (j : ℕ) : Bool := prev.elim true (fun p => decide (p.2 ≠ j))

theorem mergeChain_cons (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j : ℕ) (rest : List (ℕ × ℕ)) :
    mergeChain na nb prev ((i, j) :: rest) =
      ⟨cbag na i ∪ cbag nb j, (if nw1 prev i = true then cjunk na i else []) ++
        (if nw2 prev j = true then cjunk nb j else [])⟩ :: mergeChain na nb (some (i, j)) rest := rfl

theorem chainToRT_merge_last (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j : ℕ) (K : List RT) :
    AR.chainToRT (mergeChain na nb prev [(i, j)]) K =
      RT.node (cbag na i ∪ cbag nb j)
        ((if nw1 prev i = true then cjunk na i else []) ++ (if nw2 prev j = true then cjunk nb j else []) ++ K) := by
  rw [mergeChain_cons]
  rfl

theorem chainToRT_merge_cons (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j i' j' : ℕ)
    (rest : List (ℕ × ℕ)) (K : List RT) :
    AR.chainToRT (mergeChain na nb prev ((i, j) :: (i', j') :: rest)) K =
      RT.node (cbag na i ∪ cbag nb j)
        ((if nw1 prev i = true then cjunk na i else []) ++ (if nw2 prev j = true then cjunk nb j else []) ++
          [AR.chainToRT (mergeChain na nb (some (i, j)) ((i', j') :: rest)) K]) := by
  rw [mergeChain_cons na nb prev i j ((i', j') :: rest), mergeChain_cons na nb (some (i, j)) i' j' rest]
  rfl

theorem chain_claim {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) :
    ∀ (Q : List (ℕ × ℕ)) (i j : ℕ) (prev : Option (ℕ × ℕ)),
      Q.head? = some (i, j) → Q.getLast? = some (nA.length - 1, nB.length - 1) → Q.IsChain LStep →
      (∀ p, prev = some p → LStep p (i, j)) → i < nA.length → j < nB.length →
      ∀ T, T = AR.chainToRT (mergeChain nA nB prev Q) kMT →
        T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
        (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i (nw1 prev i) ∨ x ∈ PA nB kBT j (nw2 prev j)) ∧
        (∀ X, (X = cbag nA i ∨ (nw1 prev i = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨
          ∃ K ∈ succL nA kAT i, X ∈ K.bags) → ∃ Y ∈ T.bags, X ⊆ Y) ∧
        (∀ X, (X = cbag nB j ∨ (nw2 prev j = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨
          ∃ K ∈ succL nB kBT j, X ∈ K.bags) → ∃ Y ∈ T.bags, X ⊆ Y) := by
  intro Q
  induction Q with
  | nil => intro i j prev h; simp at h
  | cons q rest ih =>
    intro i j prev hh hl hc hp hi hj T hT
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
      rw [chainToRT_merge_last] at hT
      exact claim_last ctx hi hj (by omega) (by omega) _ _ hT
    | cons q' rest' =>
      obtain ⟨i', j'⟩ := q'
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at hl
      have hlast := chain_le_last rest' (i', j') hc.2 _ (by rw [hl]; rfl)
      simp only at hlast
      have hi' : i' < nA.length := by omega
      have hj' : j' < nB.length := by omega
      rw [chainToRT_merge_cons] at hT
      have IH := ih i' j' (some (i, j)) rfl hl hc.2 (by intro p hp; simp only [Option.some.injEq] at hp; subst hp; exact hc.1)
        hi' hj' _ rfl
      obtain ⟨hC', hR', hV', hCA', hCB'⟩ := IH
      have e1 : nw1 (some (i, j)) i' = decide (i ≠ i') := rfl
      have e2 : nw2 (some (i, j)) j' = decide (j ≠ j') := rfl
      rw [e1, e2] at hV'
      rw [e1] at hCA'
      rw [e2] at hCB'
      exact claim_step ctx hi hj hi' hj' hc.1 _ _ hC' hR' hV' hCA' hCB' hT

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeIface` -/

section

/-!
# The interface of a merged run (C3)

`merge_interface`: if `mergeAR A A' c = some M` for two canonical analyses `A`, `A'` of tree decompositions of graphs on
`Ua`, `Ub` with `Ua ∩ Ub = B` and `c` a join option of their characteristics, then `M.toRT` is connected, has the
union of the vertex sets and root bags, and contains (a superset of) every bag of `A.toRT` and `A'.toRT`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## vertices and bags of a chain -/

theorem verts_chainToRT_cons (a : CNode) (r : List CNode) (K : List RT) (x : ℕ) :
    x ∈ (AR.chainToRT (a :: r) K).verts ↔
      x ∈ a.bag ∨ (∃ J ∈ a.junk, x ∈ J.verts) ∨ x ∈ (AR.chainToRT r K).verts := by
  cases r with
  | nil =>
    rw [AR.chainToRT, RT.verts_node, AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, Finset.notMem_empty, false_or]
    constructor
    · rintro (h | ⟨k, hk | hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr ⟨k, hk, hx⟩)
    · rintro (h | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨k, Or.inr hk, hx⟩
  | cons b r =>
    rw [AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | ⟨k, hk | rfl, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr hx)
    · rintro (h | ⟨k, hk, hx⟩ | hx)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨_, Or.inr rfl, hx⟩

theorem mem_verts_chainToRT (K : List RT) : ∀ (n : List CNode) (x : ℕ),
    x ∈ (AR.chainToRT n K).verts ↔ (∃ y ∈ n, x ∈ y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, x ∈ J.verts) ∨
      ∃ K' ∈ K, x ∈ K'.verts := by
  intro n
  induction n with
  | nil => intro x; simp [AR.chainToRT, RT.verts_node]
  | cons a r ih =>
    intro x
    rw [verts_chainToRT_cons, ih x]
    constructor
    · rintro (h | ⟨J, hJ, hx⟩ | ⟨y, hy, hxy⟩ | ⟨y, hy, hx⟩ | h)
      · exact Or.inl ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, J, hJ, hx⟩)
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
      · obtain ⟨J, hJ, hxJ⟩ := hx
        exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hxJ⟩)
      · exact Or.inr (Or.inr h)
    · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | h)
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨y, hy, hxy⟩))
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inr (Or.inl ⟨J, hJ, hxJ⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, J, hJ, hxJ⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## `B`-vertices of the profile and the analysis -/

theorem verts_prof (B : Finset ℕ) : ∀ t : RT, CT.verts (RT.prof B t) = t.verts ∩ B := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.prof_node]
    ext x
    simp only [CT.mem_verts, Finset.mem_inter, RT.verts_node, List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
      · exact ⟨Or.inl h.1, h.2⟩
      · rw [ih k hk, Finset.mem_inter] at hx
        exact ⟨Or.inr ⟨k, hk, hx.1⟩, hx.2⟩
    · rintro ⟨h | ⟨k, hk, hx⟩, hxB⟩
      · exact Or.inl ⟨h, hxB⟩
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, by rw [ih k hk]; exact Finset.mem_inter.2 ⟨hx, hxB⟩⟩

theorem verts_char (B : Finset ℕ) (t : RT) : CT.verts (t.char B) = t.verts ∩ B := by
  unfold RT.char; rw [verts_norm, verts_prof]

/-- Junk contains no `B`-vertex outside the label. -/
theorem verts_inter_B_of_Jk {B S : Finset ℕ} {J : RT} (h : Jk B S J) : J.verts ∩ B ⊆ S := by
  intro v hv
  have h1 : v ∈ CT.verts (J.char B) := by rw [verts_char]; exact hv
  rw [char_eq_charF] at h1
  obtain ⟨hleaf, hsub⟩ := h
  cases hA : analyze B J with
  | run S' c ks =>
    rw [hA] at hleaf hsub h1
    simp only [AR.isLeaf, AR.kids, List.isEmpty_iff] at hleaf
    subst hleaf
    simp only [AR.charF_run, List.map_nil, CT.mem_verts] at h1
    simp only [AR.S] at hsub
    rcases h1 with h1 | ⟨k, hk, _⟩
    · exact hsub h1
    · simp at hk

/-- `B`-vertices of a canonical analysis are those of its labels. -/
theorem toRT_verts_inter_B (B : Finset ℕ) (f : Finset ℕ → ℕ) : ∀ r : AR, Canon B r →
    ∀ x, (x ∈ (AR.toRT r).verts ∧ x ∈ B) ↔ x ∈ CT.verts (AR.charF f r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    intro h x
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.toRT_run, mem_verts_chainToRT, AR.charF_run, CT.mem_verts]
    simp only [List.mem_map]
    have hS : ∀ y ∈ c, y.bag ∩ B = S := fun y hy => (h2 y hy).1
    constructor
    · rintro ⟨(⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨K', ⟨k, hk, rfl⟩, hxk⟩), hxB⟩
      · left; rw [← hS y hy]; exact Finset.mem_inter.2 ⟨hxy, hxB⟩
      · left
        exact verts_inter_B_of_Jk ((h2 y hy).2 J hJ) (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
      · right
        exact ⟨_, ⟨k, hk, rfl⟩, (ih k hk (h7 k hk) x).1 ⟨hxk, hxB⟩⟩
    · rintro (hx | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil c h1
        have : x ∈ y.bag ∩ B := by rw [hS y hy]; exact hx
        exact ⟨Or.inl ⟨y, hy, (Finset.mem_inter.1 this).1⟩, (Finset.mem_inter.1 this).2⟩
      · obtain ⟨hv, hB⟩ := (ih k hk (h7 k hk) x).2 hx
        exact ⟨Or.inr (Or.inr ⟨_, ⟨k, hk, rfl⟩, hv⟩), hB⟩

/-! ## the joined runs have the same labels -/

mutual
theorem joinC_verts_aux_rec (kmax : ℕ) : ∀ (a b c : CT), c ∈ joinC kmax a b → CT.verts a = CT.verts b
  | node S y ks, node S' y' ks', c, h => by
    obtain ⟨rfl, hl, d, kk, rfl, hkk, hd⟩ := joinC_inv h
    have := joinKids_verts_aux_rec kmax ks ks' kk hkk
    simp only [CT.verts, this]
theorem joinKids_verts_aux_rec (kmax : ℕ) : ∀ (ks ks' : List CT) (kk : List CT),
    kk ∈ joinKids kmax ks ks' → CT.vertsL ks = CT.vertsL ks'
  | [], [], _, _ => rfl
  | k :: ks, k' :: ks', kk, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, kk', hkk', rfl⟩ := h
    have h1 := joinC_verts_aux_rec kmax k k' c hc
    have h2 := joinKids_verts_aux_rec kmax ks ks' kk' hkk'
    simp only [CT.vertsL, h1, h2]
  | [], _ :: _, _, h => by simp [joinKids] at h
  | _ :: _, [], _, h => by simp [joinKids] at h
end

theorem joinC_verts_aux_pair : (type_of% @joinC_verts_aux_rec) ∧ (type_of% @joinKids_verts_aux_rec) :=
  ⟨@joinC_verts_aux_rec, @joinKids_verts_aux_rec⟩

theorem joinC_verts_aux : type_of% @joinC_verts_aux_rec := joinC_verts_aux_pair.1

/-! ## the package of an analysis of a tree decomposition -/

mutual
/-- `r` is connected, lives on `U`, and so do its kids. -/
def Pkg (U : Finset ℕ) : AR → Prop
  | .run S c ks => (AR.toRT (.run S c ks)).Conn ∧ (AR.toRT (.run S c ks)).verts ⊆ U ∧ PkgL U ks
def PkgL (U : Finset ℕ) : List AR → Prop
  | [] => True
  | k :: ks => Pkg U k ∧ PkgL U ks
end

theorem pkgL_iff (U : Finset ℕ) : ∀ ks : List AR, PkgL U ks ↔ ∀ k ∈ ks, Pkg U k
  | [] => by simp [PkgL]
  | k :: ks => by simp [PkgL, pkgL_iff U ks]

theorem pkg_run (U : Finset ℕ) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    Pkg U (.run S c ks) ↔ (AR.toRT (.run S c ks)).Conn ∧ (AR.toRT (.run S c ks)).verts ⊆ U ∧ ∀ k ∈ ks, Pkg U k := by
  simp only [Pkg, pkgL_iff]

theorem pkg_kids {U : Finset ℕ} {r : AR} (h : Pkg U r) : ∀ k ∈ r.kids, Pkg U k := by
  cases r with
  | run S c ks => exact ((pkg_run U S c ks).1 h).2.2

theorem pkg_intro {U : Finset ℕ} {r : AR} (h1 : (AR.toRT r).Conn) (h2 : (AR.toRT r).verts ⊆ U)
    (h3 : ∀ k ∈ r.kids, Pkg U k) : Pkg U r := by
  cases r with
  | run S c ks => exact (pkg_run U S c ks).2 ⟨h1, h2, h3⟩

theorem mkNode_kids_pkg {U : Finset ℕ} (S X : Finset ℕ) (junk : List RT) (core : List AR)
    (hcore : ∀ r ∈ core, Pkg U r) : ∀ k ∈ (mkNode S X junk core).kids, Pkg U k := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp [mkNode, AR.kids]
  · simp only [mkNode]
    have hk := hcore k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      simp only [AR.S, if_true, AR.kids]
      exact fun k' hk' => pkg_kids hk k' hk'
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, AR.kids]
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst hk'; exact hk
  · simp only [mkNode, AR.kids]
    intro k' hk'
    exact hcore k' (mem_sortAR.1 hk')

theorem pkg_analyze (B U : Finset ℕ) : ∀ t : RT, t.Conn → t.verts ⊆ U → Pkg U (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hc hv
    rw [analyze_node_shape]
    have hcore : ∀ r ∈ ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)), Pkg U r := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
      have hk1 := (List.mem_filter.1 hk).1
      obtain ⟨h1, -, -⟩ := (RT.conn_node_iff X ks).1 hc
      refine ih k hk1 (h1 k hk1) (fun x hx => hv ?_)
      rw [RT.verts_node]; exact Or.inr ⟨k, hk1, hx⟩
    have hkids := mkNode_kids_pkg (U := U) (X ∩ B) X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k))) _ hcore
    refine pkg_intro ?_ ?_ hkids
    · have := conn_toRT_analyze B (.node X ks) hc
      rwa [analyze_node_shape] at this
    · have := verts_toRT_analyze B (.node X ks)
      rw [analyze_node_shape] at this
      rw [this]; exact hv

/-! ## the merged run -/

theorem chainToRT_facts (K : List RT) : ∀ n : List CNode, (∀ y ∈ n, y.bag ⊆ (AR.chainToRT n K).verts) ∧
    (∀ y ∈ n, ∀ J ∈ y.junk, J.verts ⊆ (AR.chainToRT n K).verts) ∧ (∀ K' ∈ K, K'.verts ⊆ (AR.chainToRT n K).verts) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro y hy x hx
    rw [mem_verts_chainToRT]; exact Or.inl ⟨y, hy, hx⟩
  · intro y hy J hJ x hx
    rw [mem_verts_chainToRT]; exact Or.inr (Or.inl ⟨y, hy, J, hJ, hx⟩)
  · intro K' hK' x hx
    rw [mem_verts_chainToRT]; exact Or.inr (Or.inr ⟨K', hK', hx⟩)

theorem kids_iface {B Ua Ub : Finset ℕ} (kmax : ℕ) :
    ∀ (kA kB : List AR) (kk : List CT) (kM : List AR),
    (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
      t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
      MergeI (AR.toRT m) (AR.toRT a) (AR.toRT b)) →
    (∀ a ∈ kA, Canon B a ∧ Pkg Ua a) → (∀ b ∈ kB, Canon B b ∧ Pkg Ub b) →
    F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
    F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
    F3 (fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B)
      (kM.map AR.toRT) (kA.map AR.toRT) (kB.map AR.toRT) := by
  intro kA
  induction kA with
  | nil =>
    intro kB kk kM _ _ _ h4 h3
    cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
  | cons a kA ih =>
    intro kB kk kM hih hca hcb h4 h3
    cases kB with
    | nil => cases kk <;> cases kM <;> simp [F4] at h4
    | cons b kB =>
      cases kk with
      | nil => simp [F4] at h4
      | cons t kk =>
        cases kM with
        | nil => simp [F4] at h4
        | cons m kM =>
          refine ⟨⟨?_, ?_⟩, ih kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
            (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
            (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
          · exact hih a (by simp) b t m (hca a (by simp)).1 (hcb b (by simp)).1 (hca a (by simp)).2
              (hcb b (by simp)).2 h3.1 h4.1
          · have e1 := toRT_verts_inter_B B Finset.card a (hca a (by simp)).1
            have e2 := toRT_verts_inter_B B Finset.card b (hcb b (by simp)).1
            have e3 := joinC_verts_aux kmax _ _ t h3.1
            ext x
            simp only [Finset.mem_inter]
            rw [e1 x, e2 x, e3]

theorem bags_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) (X : Finset ℕ)
    (hX : X ∈ (AR.chainToRT n K).bags) :
    X = cbag n 0 ∨ (∃ J ∈ cjunk n 0, X ∈ J.bags) ∨ ∃ K' ∈ succL n K 0, X ∈ K'.bags := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := chainToRT_drop n K hlen
  rw [List.drop_zero] at this
  rw [this, RT.bags_node] at hX
  rcases hX with hX | ⟨J, hJ, hX⟩
  · exact Or.inl hX
  · rcases List.mem_append.1 hJ with hJ | hJ
    · exact Or.inr (Or.inl ⟨J, hJ, hX⟩)
    · exact Or.inr (Or.inr ⟨J, hJ, hX⟩)

theorem verts_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) (x : ℕ) :
    x ∈ (AR.chainToRT n K).verts ↔ x ∈ PA n K 0 true := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := verts_drop n K hlen x
  rw [List.drop_zero] at this
  rw [this, mem_PA, mem_vertsL, mem_vertsL]
  simp

theorem rootBag_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) :
    (AR.chainToRT n K).rootBag = cbag n 0 := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := rootBag_chainToRT_drop n K hlen
  rwa [List.drop_zero] at this

/-- **The interface of a merged run.** -/
theorem merge_interface {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M → MergeI (AR.toRT M) (AR.toRT A) (AR.toRT A') := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    have hkids := kids_iface (B := B) (Ua := Ua) (Ub := Ub) kmax kA kB tk kM
      (fun a ha b t m hca hcb hpa hpb ht hm => ih a ha b t m hca hcb hpa hpb ht hm)
      (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb⟩) hF4 hF3
    rw [AR.toRT_run] at hpA1 hpB1
    have hfA := chainToRT_facts (kA.map AR.toRT) nA
    have hfB := chainToRT_facts (kB.map AR.toRT) nB
    have ctx : MergeCtx B Ua Ub T nA nB (kA.map AR.toRT) (kB.map AR.toRT) (kM.map AR.toRT) :=
      { hU := hU
        Abag := fun x hx => ⟨fun v hv => hpA1.2.1 (hfA.1 x hx hv), (hA2 x hx).1⟩
        Bbag := fun x hx => ⟨fun v hv => hpB1.2.1 (hfB.1 x hx hv), (hB2 x hx).1⟩
        Ajunk := fun x hx J hJ => ⟨fun v hv => hpA1.2.1 (hfA.2.1 x hx J hJ hv),
          verts_inter_B_of_Jk ((hA2 x hx).2 J hJ)⟩
        Bjunk := fun x hx J hJ => ⟨fun v hv => hpB1.2.1 (hfB.2.1 x hx J hJ hv),
          verts_inter_B_of_Jk ((hB2 x hx).2 J hJ)⟩
        Akid := fun K hK => fun v hv => hpA1.2.1 (hfA.2.2 K hK hv)
        Bkid := fun K hK => fun v hv => hpB1.2.1 (hfB.2.2 K hK hv)
        Aconn := hpA1.1
        Bconn := hpB1.1
        kids := hkids }
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hclaim := chain_claim ctx Q 0 0 none (by simpa using hpath1)
      (by simpa using hpath2) hpath3 (by intro p hp; simp at hp) hnA hnB (AR.chainToRT (mergeChain nA nB none Q) (kM.map AR.toRT)) rfl
    obtain ⟨hC, hR, hV, hCA, hCB⟩ := hclaim
    have hrA : (AR.toRT (.run T nA kA)).rootBag = cbag nA 0 := by
      rw [AR.toRT_run]; exact rootBag_chain_zero hA1
    have hrB : (AR.toRT (.run T nB kB)).rootBag = cbag nB 0 := by
      rw [AR.toRT_run]; exact rootBag_chain_zero hB1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [AR.toRT_run]; exact hC
    · rw [AR.toRT_run] at *
      ext x
      rw [Finset.mem_union, hV x]
      rw [AR.toRT_run, verts_chain_zero hA1, AR.toRT_run, verts_chain_zero hB1]
      rfl
    · rw [hrA, hrB, AR.toRT_run]; exact hR
    · intro X hX
      rw [AR.toRT_run] at hX
      have hX' := bags_chain_zero hA1 X hX
      rw [AR.toRT_run]
      exact hCA X (by
        rcases hX' with h | ⟨J, hJ, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, J, hJ, h⟩)
        · exact Or.inr (Or.inr h))
    · intro X hX
      rw [AR.toRT_run] at hX
      have hX' := bags_chain_zero hB1 X hX
      rw [AR.toRT_run]
      exact hCB X (by
        rcases hX' with h | ⟨J, hJ, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, J, hJ, h⟩)
        · exact Or.inr (Or.inr h))

end Lax689794Proofs.Chars

end

end SourceModule34

-- Lax689794Proofs.Chars.MergeFinal
section SourceModule35

/-! ### `Lax689794Proofs.Chars.MergeCanon` -/

section

/-!
# The merged run is canonical, and its shape (C3)

`merge_canon`: the merged analysis `M` of `mergeAR A A' c = some M` is canonical (so `analyze B M.toRT = M`), has the
label of `A`, and the same vertices in its label tree.  Along the way: path bounds, `mergeChain` facts, `F4` lemmas.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## lattice paths -/

theorem path_bounds : ∀ (P : List (ℕ × ℕ)), P.IsChain LStep → ∀ x, P.getLast? = some x →
    ∀ p ∈ P, p.1 ≤ x.1 ∧ p.2 ≤ x.2 := by
  intro P
  induction P with
  | nil => intro _ x hx; simp at hx
  | cons p0 rest ih =>
    intro hc x hx p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact chain_le_last rest p hc x (by rw [hx]; rfl)
    · cases rest with
      | nil => simp at hp
      | cons q rest' =>
        rw [List.isChain_cons_cons] at hc
        rw [List.getLast?_cons_cons] at hx
        exact ih hc.2 x hx p hp

theorem path_zero {P : List (ℕ × ℕ)} (h : PathTo 0 0 P) : P = [(0, 0)] := by
  rcases h.split with ⟨_, _, hP⟩ | ⟨P', p, hP, hp, hst⟩
  · exact hP
  · exfalso
    unfold LStep at hst
    simp only at hst
    omega

/-! ## `mergeChain` -/

theorem mergeChain_length (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev Q).length = Q.length := by
  intro Q
  induction Q with
  | nil => intro prev; rfl
  | cons q rest ih =>
    intro prev
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons]
    simp [ih]

theorem mem_mergeChain (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)) (n : CNode),
    n ∈ mergeChain na nb prev Q → ∃ i j, (i, j) ∈ Q ∧ n.bag = cbag na i ∪ cbag nb j ∧
      ∀ J ∈ n.junk, J ∈ cjunk na i ∨ J ∈ cjunk nb j := by
  intro Q
  induction Q with
  | nil => intro prev n h; simp [mergeChain] at h
  | cons q rest ih =>
    intro prev n h
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨i, j, List.mem_cons_self, rfl, ?_⟩
      intro J hJ
      simp only [List.mem_append] at hJ
      rcases hJ with hJ | hJ
      · left; cases hb : nw1 prev i <;> simp [hb] at hJ; exact hJ
      · right; cases hb : nw2 prev j <;> simp [hb] at hJ; exact hJ
    · obtain ⟨i', j', hmem, h1, h2⟩ := ih _ n h
      exact ⟨i', j', List.mem_cons_of_mem _ hmem, h1, h2⟩

/-! ## aligned lists (four) -/

theorem F4.mem_right {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      ∀ d ∈ ds, ∃ a ∈ as, ∃ b ∈ bs, ∃ c ∈ cs, P a b c d
  | [], [], [], [], _, d, hd => by simp at hd
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨a0, by simp, b0, by simp, c0, by simp, h.1⟩
    · obtain ⟨a, ha, b, hb, c, hc, hP⟩ := F4.mem_right h.2 d hd
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hP⟩
  | [], [], [], _ :: _, h, _, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F4])

theorem F4.mem_left {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      ∀ a ∈ as, ∃ b ∈ bs, ∃ c ∈ cs, ∃ d ∈ ds, P a b c d
  | [], [], [], [], _, a, ha => by simp at ha
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b0, by simp, c0, by simp, d0, by simp, h.1⟩
    · obtain ⟨b, hb, c, hc, d, hd, hP⟩ := F4.mem_left h.2 a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, hP⟩
  | [], [], [], _ :: _, h, _, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F4])

theorem F4.pairwise {α β γ δ : Type} {P : α → β → γ → δ → Prop} {RA : α → α → Prop} {RD : δ → δ → Prop}
    (hstep : ∀ a1 b1 c1 d1 a2 b2 c2 d2, P a1 b1 c1 d1 → P a2 b2 c2 d2 → RA a1 a2 → RD d1 d2) :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      as.Pairwise RA → ds.Pairwise RD
  | [], [], [], [], _, _ => List.Pairwise.nil
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, hA => by
    rw [List.pairwise_cons] at hA ⊢
    refine ⟨fun d hd => ?_, F4.pairwise hstep h.2 hA.2⟩
    obtain ⟨a, ha, b, hb, c, hc, hP⟩ := F4.mem_right h.2 d hd
    exact hstep _ _ _ _ _ _ _ _ h.1 hP (hA.1 a ha)
  | [], [], [], _ :: _, h, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _ => absurd h (by simp [F4])

/-! ## `mergeAR` preserves the shape -/

theorem merge_canon {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M →
      Canon B M ∧ M.S = A.S ∧ M.kids.length = A.kids.length ∧
        CT.verts (AR.charF Finset.card M) = CT.verts (AR.charF Finset.card A) := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    -- the kids
    have hkids : F4 (fun a b t m => Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
        CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) kA kB tk kM := by
      have key : ∀ (kA : List AR) (kB : List AR) (kk : List CT) (kM : List AR),
          (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
            t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
            Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
              CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) →
          (∀ a ∈ kA, Canon B a ∧ Pkg Ua a) → (∀ b ∈ kB, Canon B b ∧ Pkg Ub b) →
          F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
          F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
          F4 (fun a b t m => Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
            CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) kA kB kk kM := by
        intro kA
        induction kA with
        | nil =>
          intro kB kk kM _ _ _ h4 h3
          cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
        | cons a kA ih' =>
          intro kB kk kM hih hca hcb h4 h3
          cases kB with
          | nil => cases kk <;> cases kM <;> simp [F4] at h4
          | cons b kB =>
            cases kk with
            | nil => simp [F4] at h4
            | cons t kk =>
              cases kM with
              | nil => simp [F4] at h4
              | cons m kM =>
                refine ⟨hih a (by simp) b t m (hca a (by simp)).1 (hcb b (by simp)).1 (hca a (by simp)).2
                  (hcb b (by simp)).2 h3.1 h4.1, ih' kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
                  (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
                  (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
      exact key kA kB tk kM (fun a ha b t m hca hcb hpa hpb ht hm => ih a ha b t m hca hcb hpa hpb ht hm)
        (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb⟩) hF4 hF3
    have hlens := hF4.length_eq
    -- bounds of the path
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hlenA : (nA.map (fun n => n.bag.card)).length = nA.length := List.length_map _
    have hlenB : (nB.map (fun n => n.bag.card)).length = nB.length := List.length_map _
    have hbnd := path_bounds Q hpath3 _ hpath2
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hQne : Q ≠ [] := by rintro rfl; simp at hpath1
    refine ⟨?_, rfl, hlens.2.2.symm, ?_⟩
    · rw [canon_run]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have := mergeChain_length nA nB Q none
        rw [h] at this
        exact hQne (List.length_eq_zero_iff.1 this.symm)
      · intro n hn
        obtain ⟨i, j, hij, hb, hj⟩ := mem_mergeChain nA nB Q none n hn
        have hb1 := hbnd (i, j) hij
        have hi : i < nA.length := by simp only [hlenA, hlenB] at hb1; omega
        have hj' : j < nB.length := by simp only [hlenA, hlenB] at hb1; omega
        have hmA : nA[i] ∈ nA := List.getElem_mem hi
        have hmB : nB[j] ∈ nB := List.getElem_mem hj'
        refine ⟨?_, ?_⟩
        · rw [hb, Finset.union_inter_distrib_right, cbag_mem hi, cbag_mem hj', (hA2 _ hmA).1, (hB2 _ hmB).1,
            Finset.union_self]
        · intro J hJ
          rcases hj J hJ with h | h
          · rw [cjunk_mem hi] at h; exact (hA2 _ hmA).2 J h
          · rw [cjunk_mem hj'] at h; exact (hB2 _ hmB).2 J h
      · intro m hm
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids m hm
        have := hA3 a ha
        unfold prunedB at this ⊢
        have hl := hP.2.2.1
        have hleaf : m.isLeaf = a.isLeaf := by
          unfold AR.isLeaf
          cases hm' : m.kids <;> cases ha' : a.kids <;> simp [hm', ha'] at hl ⊢
        rw [hleaf, hP.2.1]
        exact this
      · intro m hm
        have hkA : kA.length = 1 := by rw [hlens.2.2, hm]; rfl
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hkA
        obtain ⟨a', ha', b', hb', t', ht', hP⟩ := F4.mem_right hkids m (by rw [hm]; simp)
        simp only [List.mem_singleton] at ha'
        subst ha'
        rw [hP.2.1]
        exact hA4 a' rfl
      · exact F4.pairwise (RA := fun a1 a2 => CT.key T a1.char ≤ CT.key T a2.char)
          (RD := fun d1 d2 => CT.key T d1.char ≤ CT.key T d2.char)
          (by
            intro a1 b1 c1 d1 a2 b2 c2 d2 P1 P2 h
            have e1 : CT.key T d1.char = CT.key T a1.char := by
              unfold CT.key; rw [AR.char_eq_charF, AR.char_eq_charF, P1.2.2.2]
            have e2 : CT.key T d2.char = CT.key T a2.char := by
              unfold CT.key; rw [AR.char_eq_charF, AR.char_eq_charF, P2.2.2.2]
            rw [e1, e2]; exact h) hkids hA5
      · intro hkM
        have hkA : kA = [] := by
          have : kA.length = 0 := by rw [hlens.2.2, hkM]; rfl
          exact List.length_eq_zero_iff.1 this
        have hkB : kB = [] := by
          have : kB.length = 0 := by rw [← hlens.1, hkA]; rfl
          exact List.length_eq_zero_iff.1 this
        have h1 := hA6 hkA
        have h2 := hB6 hkB
        have hQ0 : PathTo 0 0 Q := by
          refine ⟨hpath1, ?_, hpath3⟩
          rw [hpath2]; simp only [hlenA, hlenB, h1, h2]
        rw [path_zero hQ0]
        rfl
      · intro k hk
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids k hk
        exact hP.1
    · ext x
      simp only [AR.charF_run, CT.mem_verts, List.mem_map]
      constructor
      · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
        · exact Or.inl h
        · obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids k hk
          exact Or.inr ⟨_, ⟨a, ha, rfl⟩, by rw [← hP.2.2.2]; exact hx⟩
      · rintro (h | ⟨_, ⟨a, ha, rfl⟩, hx⟩)
        · exact Or.inl h
        · obtain ⟨b, hb, t, ht, m, hm, hP⟩ := F4.mem_left hkids a ha
          exact Or.inr ⟨_, ⟨m, hm, rfl⟩, by rw [hP.2.2.2]; exact hx⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeSpec` -/

section

/-!
# Sizes along the merged chain: `DomC` and the width (C3)

`merge_props`: for `mergeAR A A' c = some M`, the characteristic of `M` is dominated by the join option `c`, and if all
bags of the two analysed trees have at most `kmax` elements, so do all bags of `M.toRT`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## bags of a chain -/

theorem bags_chainToRT_mem (K : List RT) : ∀ (n : List CNode), n ≠ [] → ∀ X, X ∈ (AR.chainToRT n K).bags →
    (∃ y ∈ n, X = y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, X ∈ J.bags) ∨ ∃ K' ∈ K, X ∈ K'.bags := by
  intro n
  induction n with
  | nil => intro h; exact absurd rfl h
  | cons a r ih =>
    intro _ X hX
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.bags_node] at hX
      rcases hX with rfl | ⟨k, hk, hX⟩
      · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, k, hk, hX⟩)
        · exact Or.inr (Or.inr ⟨k, hk, hX⟩)
    | cons b r =>
      rw [AR.chainToRT, RT.bags_node] at hX
      rcases hX with rfl | ⟨k, hk, hX⟩
      · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, k, hk, hX⟩)
        · rw [List.mem_singleton] at hk
          subst hk
          rcases ih (by simp) X hX with ⟨y, hy, hXy⟩ | ⟨y, hy, J, hJ, hXJ⟩ | h
          · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hXy⟩
          · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hXJ⟩)
          · exact Or.inr (Or.inr h)

theorem bags_chainToRT_sub (K : List RT) : ∀ (n : List CNode) X,
    ((∃ J ∈ (n.map (fun y => y.junk)).flatten, X ∈ J.bags) ∨ (∃ K' ∈ K, X ∈ K'.bags) ∨ (∃ y ∈ n, X = y.bag)) →
    X ∈ (AR.chainToRT n K).bags := by
  intro n
  induction n with
  | nil =>
    intro X h
    rcases h with ⟨J, hJ, _⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, _⟩
    · simp at hJ
    · rw [AR.chainToRT, RT.bags_node]; exact Or.inr ⟨K', hK', hX⟩
    · simp at hy
  | cons a r ih =>
    intro X h
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.bags_node]
      rcases h with ⟨J, hJ, hX⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, hXy⟩
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hJ
        exact Or.inr ⟨J, List.mem_append_left _ hJ, hX⟩
      · exact Or.inr ⟨K', List.mem_append_right _ hK', hX⟩
      · simp only [List.mem_singleton] at hy; subst hy; exact Or.inl hXy
    | cons b r =>
      rw [AR.chainToRT, RT.bags_node]
      rcases h with ⟨J, hJ, hX⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, hXy⟩
      · rw [List.map_cons, List.flatten_cons, List.mem_append] at hJ
        rcases hJ with hJ | hJ
        · exact Or.inr ⟨J, List.mem_append_left _ hJ, hX⟩
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inl ⟨J, hJ, hX⟩)⟩
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inr (Or.inl ⟨K', hK', hX⟩))⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hXy
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inr (Or.inr ⟨y, hy, hXy⟩))⟩

/-! ## sizes -/

theorem exists_typical_ge (a : List ℕ) {z : ℕ} (hz : z ∈ a) : ∃ w ∈ typical a, z ≤ w := by
  have hne : a ≠ [] := List.ne_nil_of_mem hz
  refine ⟨maxOf (typical a), maxOf_mem (typical_ne_nil hne), ?_⟩
  rw [maxOf_typical]; exact le_maxOf hz

theorem mergeChain_sizes (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev Q).map (fun n => n.bag.card) =
      Q.map (fun p => (cbag na p.1 ∪ cbag nb p.2).card) := by
  intro Q
  induction Q with
  | nil => intro prev; rfl
  | cons q rest ih =>
    intro prev
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons]
    simp [ih]

theorem getD_map_card {n : List CNode} {i : ℕ} (hi : i < n.length) :
    (n.map (fun x => x.bag.card)).getD i 0 = (cbag n i).card := by
  rw [cbag_mem hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem F4_domCL {Q : AR → Prop} : ∀ {as : List AR} {bs : List AR} {cs : List CT} {ds : List AR},
    F4 (fun (_ : AR) (_ : AR) t m => DomC (AR.charF Finset.card m) t ∧ Q m) as bs cs ds →
    DomCL (ds.map (AR.charF Finset.card)) cs
  | [], [], [], [], _ => trivial
  | a :: as, b :: bs, c :: cs, d :: ds, h => ⟨h.1.1, F4_domCL h.2⟩
  | [], [], [], _ :: _, h => absurd h (by simp [F4])
  | [], [], _ :: _, _, h => absurd h (by simp [F4])
  | [], _ :: _, _, _, h => absurd h (by simp [F4])
  | _ :: _, [], _, _, h => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h => absurd h (by simp [F4])

/-- **Dominance and width of the merged run.** -/
theorem merge_props {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      (∀ X ∈ (AR.toRT A).bags, X.card ≤ kmax) → (∀ X ∈ (AR.toRT A').bags, X.card ≤ kmax) →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M →
      DomC (AR.charF Finset.card M) c ∧ ∀ Y ∈ (AR.toRT M).bags, Y.card ≤ kmax := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hWA hWB hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    have hlens := hF4.length_eq
    -- kids
    have hkids : F4 (fun a b t m => DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax)
        kA kB tk kM := by
      have key : ∀ (kA : List AR) (kB : List AR) (kk : List CT) (kM : List AR),
          (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
            (∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax) → (∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax) →
            t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
            DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax) →
          (∀ a ∈ kA, Canon B a ∧ Pkg Ua a ∧ ∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax) →
          (∀ b ∈ kB, Canon B b ∧ Pkg Ub b ∧ ∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax) →
          F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
          F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
          F4 (fun a b t m => DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax)
            kA kB kk kM := by
        intro kA
        induction kA with
        | nil =>
          intro kB kk kM _ _ _ h4 h3
          cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
        | cons a kA ih' =>
          intro kB kk kM hih hca hcb h4 h3
          cases kB with
          | nil => cases kk <;> cases kM <;> simp [F4] at h4
          | cons b kB =>
            cases kk with
            | nil => simp [F4] at h4
            | cons t kk =>
              cases kM with
              | nil => simp [F4] at h4
              | cons m kM =>
                have hca' := hca a (by simp)
                have hcb' := hcb b (by simp)
                refine ⟨hih a (by simp) b t m hca'.1 hcb'.1 hca'.2.1 hcb'.2.1 hca'.2.2 hcb'.2.2 h3.1 h4.1,
                  ih' kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
                  (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
                  (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
      -- bags of the kids are bags of the parent
      have hbagsA : ∀ a ∈ kA, ∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax := by
        intro a ha X hX
        apply hWA
        rw [AR.toRT_run]
        exact bags_chainToRT_sub _ nA X (Or.inr (Or.inl ⟨AR.toRT a, List.mem_map.2 ⟨a, ha, rfl⟩, hX⟩))
      have hbagsB : ∀ b ∈ kB, ∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax := by
        intro b hb X hX
        apply hWB
        rw [AR.toRT_run]
        exact bags_chainToRT_sub _ nB X (Or.inr (Or.inl ⟨AR.toRT b, List.mem_map.2 ⟨b, hb, rfl⟩, hX⟩))
      exact key kA kB tk kM (fun a ha b t m hca hcb hpa hpb hwa hwb ht hm => ih a ha b t m hca hcb hpa hpb hwa hwb ht hm)
        (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha, hbagsA a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb, hbagsB b hb⟩)
        hF4 hF3
    -- path data
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hdom := (findPath_spec hQ).2
    have hlenA : (nA.map (fun n => n.bag.card)).length = nA.length := List.length_map _
    have hlenB : (nB.map (fun n => n.bag.card)).length = nB.length := List.length_map _
    have hbnd := path_bounds Q hpath3 _ hpath2
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hfA := chainToRT_facts (kA.map AR.toRT) nA
    have hfB := chainToRT_facts (kB.map AR.toRT) nB
    rw [AR.toRT_run] at hpA1 hpB1
    -- inside the path
    have hin : ∀ p ∈ Q, p.1 < nA.length ∧ p.2 < nB.length := by
      intro p hp
      have := hbnd p hp
      simp only [hlenA, hlenB] at this
      omega
    -- the size at a path point
    have hsize : ∀ p ∈ Q, (cbag nA p.1 ∪ cbag nB p.2).card =
        (nA.map (fun n => n.bag.card)).getD p.1 0 + (nB.map (fun n => n.bag.card)).getD p.2 0 - T.card := by
      intro p hp
      obtain ⟨hi, hj⟩ := hin p hp
      have hmA : nA[p.1] ∈ nA := List.getElem_mem hi
      have hmB : nB[p.2] ∈ nB := List.getElem_mem hj
      rw [getD_map_card hi, getD_map_card hj]
      have hAB : cbag nA p.1 ∩ cbag nB p.2 = T := by
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
          rw [cbag_mem hi] at h1; rw [cbag_mem hj] at h2
          have hxB : x ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨(hpA1.2.1 (hfA.1 _ hmA h1)), hpB1.2.1 (hfB.1 _ hmB h2)⟩
          rw [← (hA2 _ hmA).1]; exact Finset.mem_inter.2 ⟨h1, hxB⟩
        · intro x hx
          have h1 : x ∈ nA[p.1].bag := by rw [← (hA2 _ hmA).1] at hx; exact (Finset.mem_inter.1 hx).1
          have h2 : x ∈ nB[p.2].bag := by rw [← (hB2 _ hmB).1] at hx; exact (Finset.mem_inter.1 hx).1
          rw [cbag_mem hi, cbag_mem hj]
          exact Finset.mem_inter.2 ⟨h1, h2⟩
      have := Finset.card_union_add_card_inter (cbag nA p.1) (cbag nB p.2)
      rw [hAB] at this
      omega
    have hSle : ∀ p ∈ Q, T.card ≤ (nA.map (fun n => n.bag.card)).getD p.1 0 := by
      intro p hp
      obtain ⟨hi, _⟩ := hin p hp
      have hmA : nA[p.1] ∈ nA := List.getElem_mem hi
      rw [getD_map_card hi, cbag_mem hi]
      apply Finset.card_le_card
      rw [← (hA2 _ hmA).1]; exact Finset.inter_subset_left
    have hpathSums : ∀ z ∈ pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q,
        T.card ≤ z := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := hSle p hp
      omega
    have hsizes : (mergeChain nA nB none Q).map (fun n => n.bag.card) =
        (pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q).map (· - T.card) := by
      rw [mergeChain_sizes]
      unfold pathSum
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp]
      exact hsize p hp
    constructor
    · rw [AR.charF_run]
      refine ⟨rfl, ?_, ?_⟩
      · have : (List.map (fun n => Finset.card n.bag) (mergeChain nA nB none Q)) =
            (pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q).map (· - T.card) := hsizes
        rw [this, typical_map_sub _ _ hpathSums]
        exact hdom
      · exact F4_domCL hkids
    · intro Y hY
      rw [AR.toRT_run] at hY
      have hne : mergeChain nA nB none Q ≠ [] := by
        intro h
        have := mergeChain_length nA nB Q none
        rw [h] at this
        have hQne : Q ≠ [] := by rintro rfl; simp at hpath1
        exact hQne (List.length_eq_zero_iff.1 this.symm)
      rcases bags_chainToRT_mem _ _ hne Y hY with ⟨y, hy, rfl⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨K', hK', hYK⟩
      · -- a merged chain bag
        have hmem : y.bag.card ∈ (mergeChain nA nB none Q).map (fun n => n.bag.card) :=
          List.mem_map.2 ⟨y, hy, rfl⟩
        rw [hsizes] at hmem
        obtain ⟨z, hz, hzeq⟩ := List.mem_map.1 hmem
        obtain ⟨w, hw, hzw⟩ := exists_typical_ge _ hz
        obtain ⟨y', hy', hwy⟩ := hdom.exists_le (List.mem_map.2 ⟨w, hw, rfl⟩)
        have hall := (List.all_eq_true.1 (List.mem_filter.1 hd).2) y' hy'
        simp only [decide_eq_true_eq] at hall
        omega
      · obtain ⟨i, j, hij, hb, hj⟩ := mem_mergeChain nA nB Q none y hy
        obtain ⟨hi, hj'⟩ := hin (i, j) hij
        simp only at hi hj'
        rcases hj J hJ with h | h
        · rw [cjunk_mem hi] at h
          apply hWA
          rw [AR.toRT_run]
          exact bags_chainToRT_sub _ nA Y (Or.inl ⟨J, List.mem_flatten.2 ⟨nA[i].junk,
            List.mem_map.2 ⟨nA[i], List.getElem_mem hi, rfl⟩, h⟩, hYJ⟩)
        · rw [cjunk_mem hj'] at h
          apply hWB
          rw [AR.toRT_run]
          exact bags_chainToRT_sub _ nB Y (Or.inl ⟨J, List.mem_flatten.2 ⟨nB[j].junk,
            List.mem_map.2 ⟨nB[j], List.getElem_mem hj', rfl⟩, h⟩, hYJ⟩)
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hK'
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids m hm
        exact hP.2 Y hYK

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeFinal` -/

section

/-!
# `mergeReal_spec`, `realJoin_spec`, `realize_join` (C3)

The realisation of a join option: two partial decompositions `ta`, `tb` of the two sides of a join node, and an option
`c` of the join of their characteristics, are merged by `mergeReal` into a partial decomposition of the join node
whose characteristic is dominated by `c`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem allne_analyze (B : Finset ℕ) (t : RT) : AR.All (fun _ c => c ≠ []) (analyze B t) :=
  AR.All.mono (fun _ c h => h.1) _ (analyze_all B t)

/-- `mergeReal`: for a join option `c` of the *actual* characteristics. -/
theorem mergeReal_spec {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {c : CT}
    (hc : c ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)) :
    ∃ t, mergeReal a.bag ta tb c = some t ∧ PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
  obtain ⟨hab, hsub, -, -, hcross⟩ := hg'
  have hBa : a.bag ⊆ a.under := NT.bag_subset_under a
  have hBb : a.bag ⊆ b.under := hab ▸ NT.bag_subset_under b
  have hUab : a.under ∩ b.under = a.bag := Finset.Subset.antisymm hsub (Finset.subset_inter hBa hBb)
  set B := a.bag with hB
  set A := analyze B ta with hA
  set A' := analyze B tb with hA'
  have hcA : Canon B A := analyze_canon B ta
  have hcA' : Canon B A' := analyze_canon B tb
  have hpA : Pkg a.under A := pkg_analyze B a.under ta ha.1.conn (by rw [ha.1.verts_eq])
  have hpA' : Pkg b.under A' := pkg_analyze B b.under tb hb.1.conn (by rw [hb.1.verts_eq])
  have hc' : c ∈ joinC (k + 1) (AR.charF Finset.card A) (AR.charF Finset.card A') := by
    rw [char_eq_charF, char_eq_charF] at hc; exact hc
  obtain ⟨M, hM⟩ := mergeAR_exists (k + 1) A A' c (allne_analyze B ta) (allne_analyze B tb) hc'
  have hWA : ∀ X ∈ (AR.toRT A).bags, X.card ≤ k + 1 := width_toRT_analyze B ha.2
  have hWB : ∀ X ∈ (AR.toRT A').bags, X.card ≤ k + 1 := width_toRT_analyze B hb.2
  obtain ⟨hdom, hwidth⟩ := merge_props hUab (k + 1) A A' c M hcA hcA' hpA hpA' hWA hWB hc' hM
  have hiface := merge_interface hUab (k + 1) A A' c M hcA hcA' hpA hpA' hc' hM
  have hcanon := (merge_canon hUab (k + 1) A A' c M hcA hcA' hpA hpA' hc' hM).1
  refine ⟨AR.toRT M, ?_, ⟨⟨?_, ?_, hiface.conn⟩, hwidth⟩, ?_⟩
  · unfold mergeReal
    rw [hM]; rfl
  · -- vertices
    rw [hiface.verts, verts_toRT_analyze, verts_toRT_analyze, ha.1.verts_eq, hb.1.verts_eq]
    rfl
  · -- edges
    intro u v huv hu hv
    have hcov : ∀ {X : Finset ℕ}, X ∈ ta.bags ∨ X ∈ tb.bags → u ∈ X → v ∈ X →
        ∃ Y ∈ (AR.toRT M).bags, u ∈ Y ∧ v ∈ Y := by
      intro X hX hu' hv'
      rcases hX with hX | hX
      · obtain ⟨Y, hY, hXY⟩ := hiface.bagsA X ((mem_bags_toRT_analyze B ta X).2 hX)
        exact ⟨Y, hY, hXY hu', hXY hv'⟩
      · obtain ⟨Y, hY, hXY⟩ := hiface.bagsB X ((mem_bags_toRT_analyze B tb X).2 hX)
        exact ⟨Y, hY, hXY hu', hXY hv'⟩
    simp only [NT.under, Finset.mem_union] at hu hv
    by_cases hua : u ∈ a.under
    · by_cases hva : v ∈ a.under
      · obtain ⟨X, hX, hxu, hxv⟩ := ha.1.edges u v huv hua hva
        exact hcov (Or.inl hX) hxu hxv
      · have hvb : v ∈ b.under := hv.resolve_left hva
        by_cases hub : u ∈ b.under
        · obtain ⟨X, hX, hxu, hxv⟩ := hb.1.edges u v huv hub hvb
          exact hcov (Or.inr hX) hxu hxv
        · exfalso
          have hadj : adj u v = true ∨ adj v u = true := by
            have h := huv
            simp only [Adj.graph, SimpleGraph.fromRel_adj] at h
            exact h.2
          rcases hcross u hua v hvb hadj with h | h
          · exact hub (hBb h)
          · exact hva (hBa h)
    · have hub : u ∈ b.under := hu.resolve_left hua
      by_cases hvb : v ∈ b.under
      · obtain ⟨X, hX, hxu, hxv⟩ := hb.1.edges u v huv hub hvb
        exact hcov (Or.inr hX) hxu hxv
      · have hva : v ∈ a.under := hv.resolve_right hvb
        exfalso
        have hadj : adj v u = true ∨ adj u v = true := by
          have h := huv.symm
          simp only [Adj.graph, SimpleGraph.fromRel_adj] at h
          exact h.2
        rcases hcross v hva u hub hadj with h | h
        · exact hvb (hBb h)
        · exact hua (hBa h)
  · -- the characteristic
    rw [char_eq_charF, analyze_toRT B M hcanon]
    exact hdom

/-- Join, realised. -/
theorem realize_join {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {c : CT}
    (hc : c ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)) :
    ∃ t, PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  obtain ⟨t, -, h1, h2⟩ := mergeReal_spec hg ha hb hc
  exact ⟨t, h1, h2⟩

/-- **NEW** the join step of the extraction (uses `joinC_mono`, `mergeReal_spec`). -/
theorem realJoin_spec {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {ca cb c : CT} (hca : DomC (ta.char a.bag) ca)
    (hcb : DomC (tb.char a.bag) cb) (hc : c ∈ CT.joinC (k + 1) ca cb) :
    ∃ t, realJoin (k + 1) a.bag ta tb c = some t ∧ PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  obtain ⟨d, hd, hdc⟩ := joinC_mono (k + 1) hca hcb c hc
  have hsome : ((CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)).find? (fun e => domCB e c)).isSome = true :=
    List.find?_isSome.2 ⟨d, hd, domCB_iff.2 hdc⟩
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hd0
  have hpred : DomC d0 c := domCB_iff.1 (List.find?_some (p := fun e => domCB e c) hd0)
  obtain ⟨t, ht, h1, h2⟩ := mergeReal_spec hg ha hb hmem
  refine ⟨t, ?_, h1, DomC.trans h2 hpred⟩
  unfold realJoin
  rw [hd0]
  exact ht

end Lax689794Proofs.Chars

end

end SourceModule35

-- Lax689794Proofs.Chars.Forget
section SourceModule37

/-!
# Forget (work package C1/C2a): `forgetC_wf`, `char_forget`

* `forgetC_wf` : `Wf B kmax c → Wf (B.erase x) kmax (forgetC x c)` (**new statement**).
* `char_forget` : the characteristic of a *connected* rooted tree relative to `B.erase x` is `forgetC x` of its
  characteristic relative to `B`.  (**Repaired statement**: the hypothesis `t.Conn` is necessary — without it the
  sorting of `norm` is not canonical and the equation is false; counterexample in the module docstring of
  `NormConfl`/the delivery report.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-- **`forgetC` preserves well-formedness.** -/
theorem forgetC_wf {B : Finset ℕ} {kmax : ℕ} {x : ℕ} {c : CT} (h : Wf B kmax c) :
    Wf (B.erase x) kmax (forgetC x c) := by
  have hc := conn_relabel_erase x c h.conn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold forgetC; rw [verts_norm, verts_relabel_erase, h.verts_eq]
  · exact good_norm _ (loc_relabel_erase x c (loc_of_good c h.good)) hc
  · exact conn_norm _ hc
  · exact (maxEntry_norm_le _).trans (by rw [maxEntry_relabel]; exact h.bounded)

end CT

end Lax689794Proofs.Chars

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

theorem profL_eq_map (B : Finset ℕ) (ks : List RT) : profL B ks = ks.map (prof B) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [profL, ih]

mutual
theorem relabel_prof_erase_rec (B : Finset ℕ) (x : ℕ) : ∀ t : RT,
    CT.relabel (fun S => S.erase x) (prof B t) = prof (B.erase x) t
  | .node X ks => by
    rw [prof, prof, CT.relabel, relabelL_profL_erase_rec B x ks, Finset.inter_erase]
theorem relabelL_profL_erase_rec (B : Finset ℕ) (x : ℕ) : ∀ ks : List RT,
    CT.relabelL (fun S => S.erase x) (profL B ks) = profL (B.erase x) ks
  | [] => rfl
  | k :: ks => by
    rw [profL, profL, CT.relabelL, relabel_prof_erase_rec B x k, relabelL_profL_erase_rec B x ks]
end

theorem relabel_prof_erase_pair : (type_of% @relabel_prof_erase_rec) ∧ (type_of% @relabelL_profL_erase_rec) :=
  ⟨@relabel_prof_erase_rec, @relabelL_profL_erase_rec⟩

theorem relabel_prof_erase : type_of% @relabel_prof_erase_rec := relabel_prof_erase_pair.1

mutual
theorem mem_verts_prof_rec (B : Finset ℕ) : ∀ (t : RT) (v : ℕ), v ∈ CT.verts (prof B t) ↔ v ∈ t.verts ∧ v ∈ B
  | .node X ks, v => by
    rw [prof, CT.verts_node, RT.verts, Finset.mem_union, Finset.mem_union, Finset.mem_inter,
      mem_vertsL_profL_rec B ks v]
    tauto
theorem mem_vertsL_profL_rec (B : Finset ℕ) : ∀ (ks : List RT) (v : ℕ),
    v ∈ CT.vertsL (profL B ks) ↔ v ∈ RT.vertsL ks ∧ v ∈ B
  | [], v => by simp [profL, CT.vertsL, RT.vertsL]
  | k :: ks, v => by
    rw [profL, CT.vertsL, RT.vertsL, Finset.mem_union, Finset.mem_union, mem_verts_prof_rec B k v,
      mem_vertsL_profL_rec B ks v]
    tauto
end

theorem mem_verts_prof_pair : (type_of% @mem_verts_prof_rec) ∧ (type_of% @mem_vertsL_profL_rec) :=
  ⟨@mem_verts_prof_rec, @mem_vertsL_profL_rec⟩

theorem mem_verts_prof : type_of% @mem_verts_prof_rec := mem_verts_prof_pair.1

theorem S_prof (B : Finset ℕ) (t : RT) : (prof B t).S = t.rootBag ∩ B := by
  cases t; rfl

mutual
theorem yne_prof_rec (B : Finset ℕ) : ∀ t : RT, CT.YNe (prof B t)
  | .node X ks => by
    rw [prof, CT.YNe]
    exact ⟨by simp, yneL_profL_rec B ks⟩
theorem yneL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, CT.YNeL (profL B ks)
  | [] => trivial
  | k :: ks => ⟨yne_prof_rec B k, yneL_profL_rec B ks⟩
end

theorem yne_prof_pair : (type_of% @yne_prof_rec) ∧ (type_of% @yneL_profL_rec) :=
  ⟨@yne_prof_rec, @yneL_profL_rec⟩

theorem yne_prof : type_of% @yne_prof_rec := yne_prof_pair.1

mutual
theorem conn_prof_rec (B : Finset ℕ) : ∀ t : RT, t.Conn → CT.Conn (prof B t)
  | .node X ks, h => by
    rw [prof, CT.conn_node]
    obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
    refine ⟨?_, ?_, ?_⟩
    · exact connL_profL_rec B ks h1
    · intro k hk v hv hvk
      rw [profL_eq_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
      rw [Finset.mem_inter] at hv
      rw [mem_verts_prof] at hvk
      rw [S_prof, Finset.mem_inter]
      exact ⟨h2 k0 hk0 v hv.1 hvk.1, hv.2⟩
    · rw [profL_eq_map, List.pairwise_map]
      refine h3.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_prof] at hva hvb
      rw [Finset.mem_inter]
      exact ⟨hab v hva.1 hvb.1, hva.2⟩
theorem connL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, (∀ k ∈ ks, k.Conn) → CT.ConnL (profL B ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_prof_rec B k (h k (by simp)), connL_profL_rec B ks (fun j hj => h j (by simp [hj]))⟩
end

theorem conn_prof_pair : (type_of% @conn_prof_rec) ∧ (type_of% @connL_profL_rec) :=
  ⟨@conn_prof_rec, @connL_profL_rec⟩

theorem conn_prof : type_of% @conn_prof_rec := conn_prof_pair.1

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- **Forget.**  The tree is unchanged, the boundary shrinks.  (Repaired statement: `t` must be connected.) -/
theorem char_forget (B : Finset ℕ) (x : ℕ) (t : RT) (ht : t.Conn) :
    t.char (B.erase x) = CT.forgetC x (t.char B) := by
  unfold RT.char CT.forgetC
  rw [CT.norm_relabel_norm x (RT.conn_prof B t ht) (RT.yne_prof B t), RT.relabel_prof_erase]

end Lax689794Proofs.Chars

end SourceModule37

-- Lax689794Proofs.Chars.Leaf
section SourceModule38

/-!
# The base case (work package C2a): `char_leaf`
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- The base case: a partial decomposition of the empty graph has the initial characteristic. -/
theorem char_leaf {adj : Adj} {k : ℕ} (t : RT) (h : PTD adj .leaf k t) : t.char ∅ = CT.start := by
  obtain ⟨hTD, -⟩ := h
  have hv : t.verts = ∅ := hTD.verts_eq
  have hconn : CT.Conn (t.prof ∅) := RT.conn_prof ∅ t hTD.conn
  have hsub : CT.verts (t.prof ∅) ⊆ (t.prof ∅).S := by
    intro v hvv
    rw [RT.mem_verts_prof] at hvv
    exact absurd hvv.2 (by simp)
  unfold RT.char
  rw [CT.norm_collapse _ hconn hsub]
  cases t with
  | node X ks =>
    have hX : X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv'
      have : v ∈ (RT.node X ks).verts := by rw [RT.verts]; exact Finset.mem_union_left _ hv'
      rw [hv] at this; simp at this
    subst hX
    simp [RT.prof, CT.start, CT.S, CT.y]

end Lax689794Proofs.Chars

end SourceModule38

-- Lax689794Proofs.Wrap.Nice
section SourceModule40

/-! ### `Lax689794Proofs.Wrap.NiceMany` -/

section

/-!
# Kloks' conversion, part 1: `forgetMany`, `introMany`, the child converter and the join fold (C8a)

Specifications of the building blocks of `niceOf`, each proved by induction on the list:

* `forgetMany_spec` / `introMany_spec` : shape (`Wf`), root bag, vertices, the bags occurring, the connectedness
  predicate `NConn`, and the number of nodes;
* `conv_spec`  : `conv X t = introMany (X \ bag t) (forgetMany (bag t \ X) t)` has root bag `X`;
* `fold_spec`, `fold_nconn` : the left fold of `NT.join` over trees with a common bag.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem forgetMany_nil (t : NT) : forgetMany [] t = t := rfl

theorem forgetMany_cons (x : ℕ) (l : List ℕ) (t : NT) : forgetMany (x :: l) t = forgetMany l (NT.forget x t) := rfl

theorem introMany_nil (t : NT) : introMany [] t = t := rfl

theorem introMany_cons (x : ℕ) (l : List ℕ) (t : NT) : introMany (x :: l) t = introMany l (NT.intro x t) := rfl

theorem vs_forget_eq (x : ℕ) (t : NT) : (NT.forget x t).vs = t.vs := by
  rw [vs_forget]
  apply Finset.union_eq_right.2
  intro u hu
  exact bag_subset_vs t (Finset.mem_of_mem_erase hu)

theorem vs_intro_eq (x : ℕ) (t : NT) : (NT.intro x t).vs = insert x t.vs := by
  rw [vs_intro, bag_intro]
  ext u
  simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (bag_subset_vs t h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

theorem forgetMany_spec : ∀ (l : List ℕ) (t : NT), l.Nodup → (∀ x ∈ l, x ∈ t.bag) → t.Wf →
    (forgetMany l t).Wf ∧ (forgetMany l t).bag = t.bag \ l.toFinset ∧ (forgetMany l t).vs = t.vs ∧
    (∀ Y ∈ (forgetMany l t).bs, ∃ Z ∈ t.bs, Y ⊆ Z) ∧ (∀ Y ∈ t.bs, Y ∈ (forgetMany l t).bs) ∧
    (t.NConn → (forgetMany l t).NConn) ∧ (forgetMany l t).size = t.size + l.length := by
  intro l
  induction l with
  | nil =>
    intro t _ _ hw
    rw [forgetMany_nil]
    refine ⟨hw, by simp, rfl, fun Y hY => ⟨Y, hY, Finset.Subset.refl _⟩, fun Y hY => hY,
      fun h => h, by simp⟩
  | cons x l ih =>
    intro t hnd hmem hw
    have hx : x ∈ t.bag := hmem x (by simp)
    have hnd' := List.nodup_cons.1 hnd
    have hw' : (NT.forget x t).Wf := ⟨hx, hw⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (NT.forget x t) hnd'.2
      (fun y hy => by
        rw [bag_forget]
        exact Finset.mem_erase.2 ⟨fun e => hnd'.1 (e ▸ hy), hmem y (by simp [hy])⟩) hw'
    rw [forgetMany_cons]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2, bag_forget]
      ext u; simp [and_assoc, and_comm, and_left_comm]
    · rw [h3, vs_forget_eq]
    · intro Y hY
      obtain ⟨Z, hZ, hYZ⟩ := h4 Y hY
      rw [bs_forget, List.mem_cons] at hZ
      rcases hZ with rfl | hZ
      · exact ⟨t.bag, bag_mem_bs t, hYZ.trans (by rw [bag_forget]; exact Finset.erase_subset _ _)⟩
      · exact ⟨Z, hZ, hYZ⟩
    · intro Y hY
      apply h5
      rw [bs_forget]; exact List.mem_cons_of_mem _ hY
    · intro hn
      apply h6
      simpa [NConn] using hn
    · rw [h7]; simp [NT.size]; omega

theorem introMany_spec : ∀ (l : List ℕ) (t : NT), l.Nodup → (∀ x ∈ l, x ∉ t.bag) → t.Wf →
    (introMany l t).Wf ∧ (introMany l t).bag = t.bag ∪ l.toFinset ∧ (introMany l t).vs = t.vs ∪ l.toFinset ∧
    (∀ Y ∈ (introMany l t).bs, Y ∈ t.bs ∨ Y ⊆ t.bag ∪ l.toFinset) ∧ (∀ Y ∈ t.bs, Y ∈ (introMany l t).bs) ∧
    ((∀ x ∈ l, x ∉ t.vs) → t.NConn → (introMany l t).NConn) ∧ (introMany l t).size = t.size + l.length := by
  intro l
  induction l with
  | nil =>
    intro t _ _ hw
    rw [introMany_nil]
    refine ⟨hw, by simp, by simp, fun Y hY => Or.inl hY, fun Y hY => hY,
      fun _ h => h, by simp⟩
  | cons x l ih =>
    intro t hnd hmem hw
    have hx : x ∉ t.bag := hmem x (by simp)
    have hnd' := List.nodup_cons.1 hnd
    have hw' : (NT.intro x t).Wf := ⟨hx, hw⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (NT.intro x t) hnd'.2
      (fun y hy => by
        rw [bag_intro]
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hy), hmem y (by simp [hy])⟩) hw'
    rw [introMany_cons]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2, bag_intro]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    · rw [h3, vs_intro_eq]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    · intro Y hY
      rcases h4 Y hY with hY | hY
      · rw [bs_intro, List.mem_cons] at hY
        rcases hY with rfl | hY
        · right
          rw [bag_intro]
          intro u hu
          simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hu ⊢
          tauto
        · exact Or.inl hY
      · right
        rw [bag_intro] at hY
        intro u hu
        have := hY hu
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at this ⊢
        tauto
    · intro Y hY
      apply h5
      rw [bs_intro]; exact List.mem_cons_of_mem _ hY
    · intro hv hn
      apply h6
      · intro y hy
        rw [vs_intro_eq]
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hy), hv y (by simp [hy])⟩
      · exact ⟨hv x (by simp), hn⟩
    · rw [h7]; simp [NT.size]; omega

/-- The child converter of `niceOf`: forget what the child has extra, introduce what it lacks. -/
def conv (X : Finset ℕ) (t : NT) : NT :=
  introMany ((X \ t.bag).sort (· ≤ ·)) (forgetMany ((t.bag \ X).sort (· ≤ ·)) t)

theorem conv_spec (X : Finset ℕ) (t : NT) (hw : t.Wf) :
    (conv X t).Wf ∧ (conv X t).bag = X ∧ (conv X t).vs = t.vs ∪ X ∧
    (∀ Y ∈ (conv X t).bs, (∃ Z ∈ t.bs, Y ⊆ Z) ∨ Y ⊆ X) ∧ (∀ Y ∈ t.bs, Y ∈ (conv X t).bs) ∧
    ((∀ v ∈ X, v ∈ t.vs → v ∈ t.bag) → t.NConn → (conv X t).NConn) ∧
    (conv X t).size = t.size + (t.bag \ X).card + (X \ t.bag).card := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := forgetMany_spec ((t.bag \ X).sort (· ≤ ·)) t
    (Finset.sort_nodup _ _) (fun x hx => (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 hx)).1) hw
  rw [Finset.sort_toFinset] at f2
  have hb : (forgetMany ((t.bag \ X).sort (· ≤ ·)) t).bag = t.bag ∩ X := by
    rw [f2]; ext u; simp
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := introMany_spec ((X \ t.bag).sort (· ≤ ·))
    (forgetMany ((t.bag \ X).sort (· ≤ ·)) t) (Finset.sort_nodup _ _)
    (fun x hx => by
      rw [hb]
      have := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 hx)).2
      simp [this]) f1
  simp only [Finset.sort_toFinset] at i2 i3 i4
  refine ⟨i1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conv, i2, hb]
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · rw [conv, i3, f3]
    ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hu : u ∈ t.bag
        · exact Or.inl (bag_subset_vs t hu)
        · exact Or.inr ⟨h, hu⟩
  · intro Y hY
    rw [conv] at hY
    rcases i4 Y hY with hY | hY
    · obtain ⟨Z, hZ, hYZ⟩ := f4 Y hY
      exact Or.inl ⟨Z, hZ, hYZ⟩
    · right
      refine hY.trans ?_
      rw [hb]
      intro u hu; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hu; tauto
  · intro Y hY
    exact i5 _ (f5 Y hY)
  · intro hX hn
    rw [conv]
    apply i6
    · intro x hx
      rw [f3]
      have := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 hx))
      intro hxv
      exact this.2 (hX x this.1 hxv)
    · exact f6 hn
  · rw [conv, i7, f7, Finset.length_sort, Finset.length_sort]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Wrap.Nice` -/

section

/-!
# Kloks' conversion: `niceOf_spec` (C8a)

`niceOf t` is a nice decomposition of the same graph and of the same width as the rooted decomposition `t`.

The invariants proved together by induction on `t` (`niceOf_facts`): `Wf`, root bag `= t.rootBag`, vertices `= t.verts`,
every bag of `niceOf t` is contained in a bag of `t`, every bag of `t` is a bag of `niceOf t`, and connectedness
(`NConn`) if `t.Conn`.  `niceOf_size_le_uncond` is the unconditional size bound; `niceOf_size_le` is in `Wrap/NiceSize`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem fold_spec : ∀ (ts : List NT) (t : NT), t.Wf → (∀ s ∈ ts, s.Wf ∧ s.bag = t.bag) →
    (ts.foldl NT.join t).Wf ∧ (ts.foldl NT.join t).bag = t.bag ∧
    (∀ u, u ∈ (ts.foldl NT.join t).vs ↔ u ∈ t.vs ∨ ∃ s ∈ ts, u ∈ s.vs) ∧
    (∀ Y, Y ∈ (ts.foldl NT.join t).bs ↔ Y ∈ t.bs ∨ ∃ s ∈ ts, Y ∈ s.bs) ∧
    (ts.foldl NT.join t).size = t.size + (ts.map NT.size).sum + ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro t hw _
    exact ⟨hw, rfl, by simp, by simp, by simp⟩
  | cons s ts ih =>
    intro t hw hs
    obtain ⟨hsw, hsb⟩ := hs s (by simp)
    have hj : (NT.join t s).Wf := ⟨hsb.symm, hw, hsw⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (NT.join t s) hj (fun s' hs' => by
      obtain ⟨a, b⟩ := hs s' (List.mem_cons_of_mem _ hs')
      exact ⟨a, by rw [b]; rfl⟩)
    simp only [List.foldl_cons]
    refine ⟨h1, by rw [h2]; rfl, ?_, ?_, ?_⟩
    · intro u
      rw [h3, vs_join]
      simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      have := bag_subset_vs t
      constructor
      · rintro ((h | h | h) | h)
        · exact Or.inl (this h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr h
    · intro Y
      rw [h4, bs_join]
      simp only [List.mem_cons, List.mem_append, exists_eq_or_imp]
      have := bag_mem_bs t
      constructor
      · rintro ((h | h | h) | h)
        · exact Or.inl (h ▸ this)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr h
    · rw [h5]; simp [NT.size]; omega

theorem fold_nconn (X : Finset ℕ) : ∀ (ts : List NT) (t : NT),
    (∀ s ∈ t :: ts, s.bag = X ∧ s.NConn) →
    (t :: ts).Pairwise (fun a b => ∀ u, u ∈ a.vs → u ∈ b.vs → u ∈ X) → (ts.foldl NT.join t).NConn := by
  intro ts
  induction ts with
  | nil => intro t h _; exact (h t (by simp)).2
  | cons s ts ih =>
    intro t h hp
    simp only [List.foldl_cons]
    rw [List.pairwise_cons, List.pairwise_cons] at hp
    obtain ⟨hts, hs, hp'⟩ := hp
    have ht := h t (by simp)
    have hs' := h s (by simp)
    apply ih
    · intro s' hs''
      rcases List.mem_cons.1 hs'' with rfl | hs''
      · refine ⟨ht.1, ?_⟩
        show (∀ u, u ∈ t.vs → u ∈ s.vs → u ∈ t.bag) ∧ t.NConn ∧ s.NConn
        exact ⟨fun u hu hu' => ht.1 ▸ hts s (by simp) u hu hu', ht.2, hs'.2⟩
      · exact h s' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs''))
    · rw [List.pairwise_cons]
      refine ⟨fun b hb u hu hub => ?_, hp'⟩
      rw [vs_join] at hu
      simp only [Finset.mem_union] at hu
      rcases hu with hu | hu | hu
      · rw [← ht.1]; exact hu
      · exact hts b (List.mem_cons_of_mem _ hb) u hu hub
      · exact hs b hb u hu hub

/-- `niceKids` is the map of the child converter. -/
theorem niceKids_eq (X : Finset ℕ) : ∀ ks : List RT, niceKids X ks = ks.map (fun k => conv X (niceOf k))
  | [] => by simp [niceKids]
  | k :: ks => by simp [niceKids, niceKids_eq X ks, conv]

theorem niceOf_node (X : Finset ℕ) (ks : List RT) :
    niceOf (.node X ks) =
      match ks.map (fun k => conv X (niceOf k)) with
      | [] => introMany (X.sort (· ≤ ·)) .leaf
      | t :: ts => ts.foldl NT.join t := by
  rw [niceOf, niceKids_eq] <;> rfl

theorem niceOf_facts : ∀ t : RT, (niceOf t).Wf ∧ (niceOf t).bag = t.rootBag ∧ (niceOf t).vs = t.verts ∧
    (∀ Y ∈ (niceOf t).bs, ∃ Z ∈ t.bags, Y ⊆ Z) ∧ (∀ Z ∈ t.bags, Z ∈ (niceOf t).bs) ∧
    (t.Conn → (niceOf t).NConn) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rcases ks with _ | ⟨k, ks'⟩
    · -- a leaf of the rooted tree
      rw [niceOf_node]
      simp only [List.map_nil]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := introMany_spec (X.sort (· ≤ ·)) .leaf (Finset.sort_nodup _ _)
        (fun x _ => by simp) trivial
      simp only [Finset.sort_toFinset] at i2 i3 i4
      refine ⟨i1, by simpa [RT.rootBag] using i2, by simpa [RT.verts, RT.vertsL] using i3, ?_, ?_, ?_⟩
      · intro Y hY
        rcases i4 Y hY with hY | hY
        · exact ⟨X, by simp [RT.bags, RT.bagsL], by simp at hY; simp [hY]⟩
        · exact ⟨X, by simp [RT.bags, RT.bagsL], by simpa using hY⟩
      · intro Z hZ
        have : Z = X := by simpa [RT.bags, RT.bagsL] using hZ
        subst this
        have := bag_mem_bs (introMany (Z.sort (· ≤ ·)) .leaf)
        rwa [i2, bag_leaf, Finset.empty_union] at this
      · intro _
        apply i6 (fun x _ => by simp) trivial
    · -- some kids
      have hk : ∀ k' ∈ k :: ks', (niceOf k').Wf := fun k' hk' => (ih k' hk').1
      let f : RT → NT := fun k => conv X (niceOf k)
      have hf : ∀ k' ∈ k :: ks', (f k').Wf ∧ (f k').bag = X ∧ (f k').vs = k'.verts ∪ X ∧
          (∀ Y ∈ (f k').bs, (∃ Z ∈ k'.bags, Y ⊆ Z) ∨ Y ⊆ X) ∧ (∀ Y ∈ k'.bags, Y ∈ (f k').bs) ∧
          (k'.Conn → (∀ v ∈ X, v ∈ k'.verts → v ∈ k'.rootBag) → (f k').NConn) ∧ True := by
        intro k' hk'
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih k' hk'
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := conv_spec X (niceOf k') a1
        refine ⟨c1, c2, by rw [c3, a3], ?_, ?_, ?_, trivial⟩
        · intro Y hY
          rcases c4 Y hY with ⟨Z, hZ, hYZ⟩ | hY
          · obtain ⟨Z', hZ', hZZ'⟩ := a4 Z hZ
            exact Or.inl ⟨Z', hZ', hYZ.trans hZZ'⟩
          · exact Or.inr hY
        · intro Y hY; exact c5 Y (a5 Y hY)
        · intro hc hX
          exact c6 (by rw [a3, a2]; exact hX) (a6 hc)
      have hfun : niceOf (.node X (k :: ks')) = (ks'.map f).foldl NT.join (f k) := by
        rw [niceOf_node]; simp [f]
      rw [hfun]
      obtain ⟨g1, g2, g3, g4, g5⟩ := fold_spec (ks'.map f) (f k) (hf k (by simp)).1 (by
        intro s hs
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hs
        exact ⟨(hf k' (List.mem_cons_of_mem _ hk')).1, by rw [(hf k' (List.mem_cons_of_mem _ hk')).2.1,
          (hf k (by simp)).2.1]⟩)
      have hroot : (f k).bag = X := (hf k (by simp)).2.1
      refine ⟨g1, by rw [g2, hroot]; rfl, ?_, ?_, ?_, ?_⟩
      · ext u
        rw [g3]
        simp only [RT.verts_node, List.mem_map, exists_exists_and_eq_and]
        rw [(hf k (by simp)).2.2.1]
        constructor
        · rintro (h | ⟨k', hk', h⟩)
          · rcases Finset.mem_union.1 h with h | h
            · exact Or.inr ⟨k, by simp, h⟩
            · exact Or.inl h
          · rw [(hf k' (List.mem_cons_of_mem _ hk')).2.2.1] at h
            rcases Finset.mem_union.1 h with h | h
            · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', h⟩
            · exact Or.inl h
        · rintro (h | ⟨k', hk', h⟩)
          · exact Or.inl (Finset.mem_union_right _ h)
          · rcases List.mem_cons.1 hk' with rfl | hk'
            · exact Or.inl (Finset.mem_union_left _ h)
            · exact Or.inr ⟨k', hk', by
                rw [(hf k' (List.mem_cons_of_mem _ hk')).2.2.1]; exact Finset.mem_union_left _ h⟩
      · intro Y hY
        rcases (g4 Y).1 hY with hY | ⟨s, hs, hY⟩
        · rcases (hf k (by simp)).2.2.2.1 Y hY with h | h
          · obtain ⟨Z, hZ, hYZ⟩ := h
            exact ⟨Z, by rw [RT.bags_node]; exact Or.inr ⟨k, by simp, hZ⟩, hYZ⟩
          · exact ⟨X, by simp [RT.bags], h⟩
        · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hs
          rcases (hf k' (List.mem_cons_of_mem _ hk')).2.2.2.1 Y hY with ⟨Z, hZ, hYZ⟩ | h
          · exact ⟨Z, by rw [RT.bags_node]; exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hZ⟩, hYZ⟩
          · exact ⟨X, by simp [RT.bags], h⟩
      · intro Z hZ
        rw [RT.bags_node] at hZ
        rw [g4]
        rcases hZ with rfl | ⟨k', hk', hZ⟩
        · left
          rw [← hroot]
          exact bag_mem_bs _
        · rcases List.mem_cons.1 hk' with rfl | hk'
          · exact Or.inl ((hf k' (by simp)).2.2.2.2.1 Z hZ)
          · exact Or.inr ⟨f k', List.mem_map.2 ⟨k', hk', rfl⟩,
              (hf k' (List.mem_cons_of_mem _ hk')).2.2.2.2.1 Z hZ⟩
      · intro hc
        obtain ⟨hc1, hc2, hc3⟩ := (RT.conn_node_iff X _).1 hc
        apply fold_nconn X
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact ⟨hroot, (hf k (by simp)).2.2.2.2.2.1 (hc1 k (by simp)) (hc2 k (by simp))⟩
          · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hs
            have hk'' := List.mem_cons_of_mem k hk'
            exact ⟨(hf k' hk'').2.1, (hf k' hk'').2.2.2.2.2.1 (hc1 k' hk'') (hc2 k' hk'')⟩
        · have hm : ((k :: ks').map f) = f k :: ks'.map f := rfl
          rw [← hm, List.pairwise_map]
          refine (List.Pairwise.and_mem.1 hc3).imp ?_
          rintro a b ⟨ha, hb, hab⟩ u hua hub
          rw [(hf a ha).2.2.1] at hua
          rw [(hf b hb).2.2.1] at hub
          rcases Finset.mem_union.1 hua with h | h
          · rcases Finset.mem_union.1 hub with h' | h'
            · exact hab u h h'
            · exact h'
          · exact h

end Lax689794Proofs.Chars

end

end SourceModule40

-- Lax689794Proofs.Wrap.Decompose
section SourceModule41

/-! ### `Lax689794Proofs.Trees.AddEverywhere` -/

section

/-!
# Adding a vertex to every bag of a nice tree (T2, BP2 part 1)

`NT.addEverywhere v` puts an introduce node above every leaf.  Everything is proved by induction on `NT`,
through the local characterisation of `RT.Conn` (`NT.NConn`).

Statement audit note: BP2 states `bag_addEverywhere` without hypotheses.  That is false (`t = forget v (intro v leaf)`);
the correct hypotheses are `t.Wf` and `v ∉ t.vs` (`v` occurs nowhere), which is what `addEverywhere_isNiceTD` has.
-/

namespace Lax689794Proofs.Trees

namespace NT

lemma not_mem_vs_intro {v u : ℕ} {c : NT} (h : v ∉ vs (intro u c)) : v ∉ vs c ∧ v ≠ u := by
  simp only [vs_intro, Finset.mem_union, not_or, bag_intro, Finset.mem_insert] at h
  tauto

lemma not_mem_vs_forget {v u : ℕ} {c : NT} (h : v ∉ vs (forget u c)) : v ∉ vs c := by
  simp only [vs_forget, Finset.mem_union, not_or] at h
  exact h.2

lemma not_mem_vs_join {v : ℕ} {a b : NT} (h : v ∉ vs (join a b)) : v ∉ vs a ∧ v ∉ vs b := by
  simp only [vs_join, Finset.mem_union, not_or] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The bag of the root after adding `v` everywhere. -/
theorem bag_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) :
    (addEverywhere v t).bag = insert v t.bag := by
  induction t with
  | leaf => simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp [addEverywhere, ih hc hv', Finset.insert_comm u v]
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bag_forget, ih hc hv']
    exact Finset.erase_insert_of_ne this
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp [addEverywhere, ih₁ ha hva]

theorem size_addEverywhere_le (v : ℕ) (t : NT) : (addEverywhere v t).size ≤ 2 * t.size := by
  induction t with
  | leaf => simp [addEverywhere, size]
  | intro u c ih => simp only [addEverywhere, size]; omega
  | forget u c ih => simp only [addEverywhere, size]; omega
  | join a b ih₁ ih₂ => simp only [addEverywhere, size]; omega

theorem wf_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) : (addEverywhere v t).Wf := by
  induction t with
  | leaf => simp [addEverywhere, Wf]
  | intro u c ih =>
    obtain ⟨hu, hc⟩ := hw
    obtain ⟨hv', hne⟩ := not_mem_vs_intro hv
    refine ⟨?_, ih hc hv'⟩
    rw [bag_addEverywhere v c hc hv']
    simp [Ne.symm hne, hu]
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    refine ⟨?_, ih hc hv'⟩
    rw [bag_addEverywhere v c hc hv']
    exact Finset.mem_insert_of_mem hu
  | join a b ih₁ ih₂ =>
    obtain ⟨hab, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    refine ⟨?_, ih₁ ha hva, ih₂ hb hvb⟩
    rw [bag_addEverywhere v a ha hva, bag_addEverywhere v b hb hvb, hab]

theorem vs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) :
    (addEverywhere v t).vs = insert v t.vs := by
  induction t with
  | leaf => simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, vs_intro, bag_intro]
    rw [bag_addEverywhere v c hc hv', ih hc hv']
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  | forget u c ih =>
    obtain ⟨-, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    simp only [addEverywhere, vs_forget, bag_forget]
    rw [bag_addEverywhere v c hc hv', ih hc hv']
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, vs_join]
    rw [bag_addEverywhere v a ha hva, ih₁ ha hva, ih₂ hb hvb]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Every bag of the new tree is `∅` (a new leaf) or an old bag plus `v`. -/
theorem mem_bs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) {X : Finset ℕ}
    (hX : X ∈ bs (addEverywhere v t)) : X = ∅ ∨ ∃ Y ∈ bs t, X = insert v Y := by
  induction t with
  | leaf =>
    simp only [addEverywhere, bs_intro, bs_leaf, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · right; exact ⟨∅, by simp, by simp⟩
    · left; rfl
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, bs_intro, List.mem_cons] at hX
    rcases hX with hX | hX
    · right
      refine ⟨(intro u c).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_intro, bag_intro, bag_addEverywhere v c hc hv']; simp [Finset.insert_comm u v]
    · rcases ih hc hv' hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have hne : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bs_forget, List.mem_cons] at hX
    rcases hX with hX | hX
    · right
      refine ⟨(forget u c).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_forget, bag_forget, bag_addEverywhere v c hc hv']; simp [Finset.erase_insert_of_ne hne]
    · rcases ih hc hv' hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, bs_join, List.mem_cons, List.mem_append] at hX
    rcases hX with hX | hX | hX
    · right
      refine ⟨(join a b).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_join, bag_addEverywhere v a ha hva]
    · rcases ih₁ ha hva hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
    · rcases ih₂ hb hvb hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩

/-- Every old bag plus `v` is a bag of the new tree. -/
theorem insert_mem_bs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) {Y : Finset ℕ}
    (hY : Y ∈ bs t) : insert v Y ∈ bs (addEverywhere v t) := by
  induction t with
  | leaf =>
    simp only [bs_leaf, List.mem_singleton] at hY
    subst hY
    simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, bs_intro, List.mem_cons] at hY ⊢
    rcases hY with hY | hY
    · left; rw [hY, bag_intro, bag_intro, bag_addEverywhere v c hc hv']; simp [Finset.insert_comm u v]
    · exact Or.inr (ih hc hv' hY)
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have hne : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bs_forget, List.mem_cons] at hY ⊢
    rcases hY with hY | hY
    · left; rw [hY, bag_forget, bag_forget, bag_addEverywhere v c hc hv']; simp [Finset.erase_insert_of_ne hne]
    · exact Or.inr (ih hc hv' hY)
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, bs_join, List.mem_cons, List.mem_append] at hY ⊢
    rcases hY with hY | hY | hY
    · left; rw [hY, bag_addEverywhere v a ha hva]
    · exact Or.inr (Or.inl (ih₁ ha hva hY))
    · exact Or.inr (Or.inr (ih₂ hb hvb hY))

theorem nconn_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) (hn : NConn t) :
    NConn (addEverywhere v t) := by
  induction t with
  | leaf => simp [addEverywhere, NConn]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    obtain ⟨hu, hnc⟩ := hn
    refine ⟨?_, ih hc hv' hnc⟩
    rw [vs_addEverywhere v c hc hv']
    have hne : u ≠ v := by
      intro h; subst h
      exact hv (by simp)
    simp [hne, hu]
  | forget u c ih =>
    obtain ⟨-, hc⟩ := hw
    exact ih hc (not_mem_vs_forget hv) hn
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    obtain ⟨hj, hna, hnb⟩ := hn
    refine ⟨?_, ih₁ ha hva hna, ih₂ hb hvb hnb⟩
    intro x hxa hxb
    rw [vs_addEverywhere v a ha hva] at hxa
    rw [vs_addEverywhere v b hb hvb] at hxb
    rw [bag_addEverywhere v a ha hva]
    rcases Finset.mem_insert.1 hxa with rfl | hxa
    · simp
    · rcases Finset.mem_insert.1 hxb with rfl | hxb
      · simp
      · exact Finset.mem_insert_of_mem (hj x hxa hxb)

/-- **The wrapper's step.**  Adding `v` (with arbitrary neighbours among the existing vertices `U`) to every bag of a
nice decomposition of `G[U]` of width `≤ k` gives a nice decomposition of `G[U ∪ {v}]` of width `≤ k + 1`. -/
theorem addEverywhere_isNiceTD {G : SimpleGraph ℕ} {U : Finset ℕ} {t : NT} {k v : ℕ}
    (h : t.IsNiceTD G U k) (hv : v ∉ U) :
    (addEverywhere v t).IsNiceTD G (insert v U) (k + 1) := by
  obtain ⟨hw, hTD, hwd⟩ := h
  have hU : t.vs = U := hTD.verts_eq
  have hv' : v ∉ t.vs := hU ▸ hv
  refine ⟨wf_addEverywhere v t hw hv', ⟨?_, ?_, ?_⟩, ?_⟩
  · show (addEverywhere v t).vs = _
    rw [vs_addEverywhere v t hw hv', hU]
  · intro a b hab ha hb
    have inU : ∀ x, x ∈ U → ∃ X ∈ bs t, x ∈ X := fun x hx => (mem_vs_iff t x).1 (hU ▸ hx)
    rcases Finset.mem_insert.1 ha with h1 | ha'
    · rcases Finset.mem_insert.1 hb with h2 | hb'
      · exact absurd (h1.trans h2.symm ▸ hab) (G.loopless.irrefl _)
      · obtain ⟨X, hX, hbX⟩ := inU b hb'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, h1 ▸ Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem hbX⟩
    · rcases Finset.mem_insert.1 hb with h2 | hb'
      · obtain ⟨X, hX, haX⟩ := inU a ha'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, Finset.mem_insert_of_mem haX,
          h2 ▸ Finset.mem_insert_self _ _⟩
      · obtain ⟨X, hX, haX, hbX⟩ := hTD.edges a b hab ha' hb'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, Finset.mem_insert_of_mem haX,
          Finset.mem_insert_of_mem hbX⟩
  · exact (conn_toRT_iff (wf_addEverywhere v t hw hv')).2
      (nconn_addEverywhere v t hw hv' ((conn_toRT_iff hw).1 hTD.conn))
  · intro X hX
    rcases mem_bs_addEverywhere v t hw hv' hX with rfl | ⟨Y, hY, rfl⟩
    · simp
    · have hYU : Y ⊆ U := hU ▸ vs_subset_of_mem_bs hY
      have hvY : v ∉ Y := fun h => hv (hYU h)
      rw [Finset.card_insert_of_notMem hvY]
      have := hwd Y hY
      omega

end NT

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge1Root` -/

/-!
# Rooted trees given by a parent function

Generic graph theory for `Trees/Bridge1`: a tree is the same thing as a finite type with a root, a parent function
`par` (with `par r = r`) and a depth `d` strictly decreasing along `par`.  This file proves

* `Rooted.isTree`     : the graph `rgraph par` of such data is a tree;
* `exists_rooting`    : every finite tree, rooted at any `r`, is of this form;
* `Desc`, `exit`      : the descendant relation and the "exit lemma" for connected vertex sets.
-/

/-! ### descendants -/

/-! ### exit lemma and top-connectedness -/

/-! ### `Lax689794Proofs.Trees.Bridge1To` -/

/-!
# Bridge 1, direction (→): an abstract tree decomposition folds into an `RT`

A rooted tree given by a parent function (`Rooted`) with bags whose occurrence sets are connected folds into an
`RT` with `Conn`; then the concept's `TreeDecomposition` is rooted (`exists_rooting`) and folded.
-/

/-! ### `Lax689794Proofs.Trees.Bridge1Paths` -/

/-!
# Nodes of an `RT` as paths

`paths t` is the (finite) set of paths (child indices from the root) of an `RT`; `bagAt t p` the bag at a path.
-/

/-! ### `Lax689794Proofs.Trees.Bridge1From` -/

/-!
# Bridge 1, direction (←): an `RT` decomposition is a `TreeDecomposition`

The abstract tree lives on the nodes-as-paths of the `RT` (`RT.paths`); the parent of a path drops its last step.
-/

/-! ### `Lax689794Proofs.Trees.Bridge1` -/

/-!
# Bridge 1: `RT ↔ Lax228581.Treewidth.TreeDecomposition`

* `hasTreewidthAtMost_iff_rt` : the concept's `HasTreewidthAtMost` in terms of `RT`.
  (→) roots the abstract tree (`exists_rooting`: parent function and depth from the distance to the root) and
  folds it into an `RT` by induction on the descendant sets (`exists_rt_sub`); `Conn` follows from the
  connectedness of the occurrence sets via the *exit lemma*.
  (←) builds the abstract tree on the nodes-as-paths of the `RT` (`RT.paths`), parent = drop the last step;
  connectedness of an occurrence set follows from its top element (`RT.top_exists`).
* `hasTreewidthAtMost_prefix` : monotonicity under induced subgraphs on initial segments, via `RT.restrict`.

Files: `Bridge1Root` (parent-function trees), `Bridge1Rt` (basic `RT` facts), `Bridge1To`, `Bridge1Paths`,
`Bridge1From`, `Bridge1Restrict`.
-/

/-! ### `Lax689794Proofs.Trees.WordLayout` -/

/-!
# Nice-decomposition words in arbitrary layout (T2)

`GraphWords.NiceDecomposition` allows *any* topological layout of the nodes (the first child of a node is the node just
before it; the second child of a join is an arbitrary earlier node) and arbitrary junk in the unused fields of a record.
`NT.encode` produces only one canonical layout.  So the word format is read by `ofWord`, which ignores the junk and the
layout, and everything in this file is proved for an *arbitrary* word `D` satisfying `Lay n D` (the graph-independent
half of `NiceDecomposition`).

Notation: `N = nodeCount D`; `bagN n D i` is `bagAt n D i` with vertices as naturals; `ofWord D i` is the nice tree
rooted at node `i`; `desc D i` the set of nodes of that subtree.
-/

/-! ## bags as sets of naturals -/

/-! ## the layout conditions -/

/-! ## the tree read off a word -/

/-! ### `Lax689794Proofs.Trees.WordDesc` -/

/-!
# The subtree of a node of a word in arbitrary layout (T2)

`desc D i` (the nodes below `i`) satisfies: it is closed under children, contained in `[0, i]`, transitive, its members
are linearly ordered along parent chains, the two subtrees of a join are disjoint, and `desc D (N-1)` is everything.
All from `Lay` (the unique parent).
-/

/-! ### `Lax689794Proofs.Trees.WordTree` -/

/-!
# The nice tree read off a word (T2)

For a word `D` with `Lay n D`, `ofWord D i` is a well-formed nice tree whose root bag is `bagAt i`, whose nodes
correspond to `desc D i`, and whose `RT.Conn` is the conjunction of the local conditions `Loc` on those nodes.
-/

/-! ### `Lax689794Proofs.Trees.WordConn` -/

/-!
# Connectedness of occurrence sets in the word tree (T2)

`ConnOn D S`: the set `S` of nodes is nonempty and any two of its members are joined by a chain of tree edges
staying in `S`.  We prove, for a word with `Lay n D`:

* `Lay.loc_of_connOn`: if all the occurrence sets are connected, the local conditions `Loc` hold (a *cut* argument:
  the subtree below a node `c` is left only through `c`);
* `Lay.connOn_of_loc`: conversely, the local conditions give connected occurrence sets (a *gluing* induction).
-/

/-! ## the cut argument -/

/-! ## the gluing argument -/

/-! ### `Lax689794Proofs.Trees.WordGraph` -/

/-!
# The word tree as a `SimpleGraph` (T2)

* `Lay.isTree`: `treeGraph D` is a tree (each node but the last has one parent, which is later; count the edges);
* `Lay.connected_iff`: connectedness of an induced subgraph of `treeGraph D` is `ConnOn`.
-/

/-! ### `Lax689794Proofs.Trees.WordBridge` -/

/-!
# `NiceDecomposition` of a word in arbitrary layout ↔ `IsNiceTD` of the tree it reads (T2)

For a word with `Lay n D` (this is the layout half of `NiceDecomposition`), the remaining fields of
`NiceDecomposition G w D` hold iff `ofWord D (N - 1)` is a nice tree decomposition of `G` of width `≤ w`.
-/

/-! ### `Lax689794Proofs.Trees.EncodeReads` -/

/-!
# The canonical word `NT.encode` (T2)

`Reads D b t`: the records of `D` from node `b` on are `NT.recs b t`.  `NT.encode t` reads `t` at `0`.
-/

/-! ### `Lax689794Proofs.Trees.Bridge2` -/

/-!
# Bridge 2: nice trees and `GraphWords.NiceDecomposition` (T2)
-/

/-! ### parents in the canonical layout -/

/-! ### `Lax689794Proofs.Wrap.Decompose` -/

section

/-!
# The vertex-by-vertex wrapper (C8a)

* `hasTW_mono`  : `HasTW` is monotone under induced subgraphs;
* `Adj.SymmOn`  : the symmetry hypothesis on adjacency that the tables need (see `Wrap/NOTES.md`);
* `ImproveSpec adj W` : the conclusion of `improve_correct` for all vertex sets `U ⊆ W` (an explicit hypothesis, so
  that the wrapper is proved independently of the tables);
* `decompose_correct`, `decompose_words` : the wrapper's specification on `Adj` / on graphs on `Fin n`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem hasTW_mono {adj : Adj} {U U' : Finset ℕ} {k : ℕ} (h : U' ⊆ U) : HasTW adj U k → HasTW adj U' k := by
  rintro ⟨t, htd, hw⟩
  refine ⟨t.restrict U', ?_, hw.restrict U'⟩
  have := htd.restrict U'
  rwa [Finset.inter_eq_right.2 h] at this

theorem hasTW_of_isNiceTD {adj : Adj} {U : Finset ℕ} {nt : NT} {k : ℕ} (h : nt.IsNiceTD adj.graph U k) :
    HasTW adj U k := ⟨nt.toRT, h.2.1, h.2.2⟩

theorem hasTW_empty (adj : Adj) (k : ℕ) : HasTW adj ∅ k :=
  hasTW_of_isNiceTD (nt := .leaf) (k := k)
    ⟨trivial, ⟨rfl, fun u v _ hu _ => absurd hu (by simp), by simp [NT.toRT, RT.Conn, RT.ConnL]⟩,
      by intro X hX; simp [NT.toRT, RT.bags, RT.bagsL] at hX; simp [hX]⟩

/-- **The adjacency function obtained from the word of a graph is symmetric on `range n`.** -/
theorem symmOn_of_encodes {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Adj}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u) : adj.SymmOn (Finset.range n) := by
  intro u hu v hv
  have hu' := Finset.mem_range.1 hu
  have hv' := Finset.mem_range.1 hv
  have := hadj ⟨u, hu'⟩ ⟨v, hv'⟩
  have := hadj ⟨v, hv'⟩ ⟨u, hu'⟩
  rw [Bool.eq_iff_iff]
  simp only at *
  rw [hadj ⟨u, hu'⟩ ⟨v, hv'⟩, hadj ⟨v, hv'⟩ ⟨u, hu'⟩]
  exact or_comm

end Lax689794Proofs.Chars

end

end SourceModule41

-- Lax689794Proofs.Chars.Extract
section SourceModule42

/-! ### `Lax689794Proofs.Chars.RealizeBranch` -/

/-!
# The new branch of an attach plan (work package C5, part 11)

`branchRT v chain M` (a chain of nested bags ending in the leaf `M ∪ {v}`) versus `pathSubtree v chain M`: profile,
vertices, tops, entries.  `Nest chain M top` says the chain is nested inside `top` and ends above `M`.
-/

/-! ## tops -/

/-! ## vertices and bags -/

/-! ### `Lax689794Proofs.Chars.RealizeAttChain` -/

/-!
# Attaching the branch to a chain (work package C5, part 12)

Lemmas about `addJunk` and the topology `TI` of a chain with an attached branch.
-/

/-! ### `Lax689794Proofs.Chars.RealizeAtt` -/

/-!
# The attach step realises `attachPlans` (work package C5, part 13)
-/

/-! ### `Lax689794Proofs.Chars.RealizeIR` -/

section

/-!
# The realisation of an introduce plan along a path (work package C5, part 14)

`ir_claim`: every plan of `introPlans v N (charF x)` is realised by `applyRun v plan path x`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## descending through a kid -/

theorem modifyNth_mid {α : Type} (f : α → α) : ∀ (l1 : List α) (a : α) (l2 : List α),
    modifyNth f l1.length (l1 ++ a :: l2) = l1 ++ f a :: l2 := by
  intro l1
  induction l1 with
  | nil => intro a l2; rfl
  | cons k l1 ih => intro a l2; simp only [List.length_cons, List.cons_append, modifyNth]; rw [ih]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeFinal` -/

section

/-!
# `applyPlan_spec`, `realIntro_spec`, `realize_intro` (work package C5)

The realisation of an introduce plan.  **Repair**: all three statements get the hypothesis
`hs : ∀ u ∈ c.under, adj u v = true → adj v u = true` (the neighbours of `v` below are read through `adj v ·` in
`NT.Good`, but the graph of the tree decomposition is the *symmetric* closure `Adj.graph`; without `hs` an edge
`{v, w}` present only as `adj w v` would need a bag containing `v` and `w ∉ c.bag`, which no realisation provides).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- **Introduce, realised.** -/
theorem realize_intro {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {c' : CT} (hc' : c' ∈ CT.introC (k + 1) v (nbrs adj v c.bag) (t.char c.bag)) :
    ∃ t', PTD adj (.intro v c) k t' ∧ DomC (t'.char (insert v c.bag)) c' := by
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hc'
  obtain ⟨path, plan, hp⟩ := IR_toPlans v _ hr
  obtain ⟨h1, h2⟩ := applyPlan_spec hg hs h hp hk
  exact ⟨_, h1, h2⟩

/-- **The introduce step of the extraction.** -/
theorem realIntro_spec {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {ca c' : CT} (hca : DomC (t.char c.bag) ca)
    (hc' : c' ∈ CT.introC (k + 1) v (nbrs adj v c.bag) ca) :
    ∃ t', realIntro (k + 1) v (nbrs adj v c.bag) c.bag t c' = some t' ∧ PTD adj (.intro v c) k t' ∧
      DomC (t'.char (insert v c.bag)) c' := by
  obtain ⟨d, hd, hdc⟩ := introC_mono (k + 1) v (nbrs adj v c.bag) hca c' hc'
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hd
  obtain ⟨path, plan, hp⟩ := IR_toPlans v _ hr
  have hsome : ((CT.introPlans v (nbrs adj v c.bag) (t.char c.bag)).find?
      (fun r => domCB (CT.norm r.2.2) c' && decide ((CT.norm r.2.2).maxEntry ≤ k + 1))).isSome = true :=
    List.find?_isSome.2 ⟨(path, plan, r), hp, by simp [domCB_iff.2 hdc, hk]⟩
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hr0
  have hpred := List.find?_some hr0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨hdom0, hk0⟩ := hpred
  obtain ⟨p1, p2⟩ := applyPlan_spec hg hs h hmem hk0
  refine ⟨_, ?_, p1, DomC.trans p2 (domCB_iff.1 hdom0)⟩
  unfold realIntro
  rw [hr0]; rfl

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesSound` -/

section

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- `under` is exactly the vertex set of the underlying tree. -/
theorem NT.under_eq_vs : ∀ t : NT, t.under = t.vs := by
  intro t
  refine Finset.Subset.antisymm (NT.under_subset_vs t) ?_
  induction t with
  | leaf => simp
  | intro v c ih =>
    rw [NT.vs_intro]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact NT.bag_subset_under (NT.intro v c) h
    · exact Finset.mem_insert_of_mem (ih h)
  | forget v c ih =>
    rw [NT.vs_forget]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact NT.bag_subset_under (NT.forget v c) h
    · exact ih h
  | join a b iha ihb =>
    rw [NT.vs_join]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ (NT.bag_subset_under a h)
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union_left _ (iha h)
      · exact Finset.mem_union_right _ (ihb h)

/-- The empty tree is a partial decomposition of the leaf. -/
theorem ptd_leaf (adj : Adj) (k : ℕ) : PTD adj .leaf k (.node ∅ []) := by
  refine ⟨⟨rfl, fun u v _ hu _ => absurd hu (by simp [NT.under]), by simp [RT.Conn, RT.ConnL]⟩, ?_⟩
  intro X hX
  simp [RT.bags, RT.bagsL] at hX
  simp [hX]

theorem tables_sound {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → ∀ c ∈ tables adj k nt,
    ∃ t, PTD adj nt k t ∧ DomC (t.char nt.bag) c
  | .leaf, _, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    refine ⟨.node ∅ [], ptd_leaf adj k, ?_⟩
    have := char_leaf (adj := adj) (k := k) (.node ∅ []) (ptd_leaf adj k)
    simp only [NT.bag]
    rw [this]
    exact CT.DomC.refl _
  | .forget x c, hg, hW, q, hq => by
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    obtain ⟨t, ht, hd⟩ := tables_sound hs hg.2 hW q0 hq0
    refine ⟨t, ht, ?_⟩
    simp only [NT.bag]
    rw [char_forget c.bag x t ht.1.conn]
    exact forgetC_mono x hd
  | .join a b, hg, hW, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨ca, hca, cb, hcb, hq⟩ := hq
    obtain ⟨ta, hta, hda⟩ := tables_sound hs hga hWa ca hca
    obtain ⟨tb, htb, hdb⟩ := tables_sound hs hgb hWb cb hcb
    rw [← hab] at hdb
    obtain ⟨d, hd, hdq⟩ := joinC_mono (k + 1) hda hdb q hq
    obtain ⟨t, ht, hdt⟩ := realize_join hg hta htb hd
    exact ⟨t, ht, hdt.trans hdq⟩
  | .intro v c, hg, hW, q, hq => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hvW : v ∈ W := hW (Finset.mem_insert_self _ _)
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    obtain ⟨t, ht, hd⟩ := tables_sound hs hgc hWc q0 hq0
    obtain ⟨d, hd', hdq⟩ := introC_mono (k + 1) v (nbrs adj v c.bag) hd q hq
    have hsym : ∀ u ∈ c.under, adj u v = true → adj v u = true := by
      intro u hu h
      rw [← hs u (hWc hu) v hvW]; exact h
    obtain ⟨t', ht', hdt⟩ := realize_intro hg hsym ht hd'
    exact ⟨t', ht', hdt.trans hdq⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.Extract` -/

section

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem findSome_exists {α β : Type} {l : List α} {f : α → Option β} {x : α} (hx : x ∈ l) {t : β}
    (hf : f x = some t) : ∃ t', l.findSome? f = some t' := by
  have : (l.findSome? f).isSome = true := List.findSome?_isSome_iff.2 ⟨x, hx, by simp [hf]⟩
  exact Option.isSome_iff_exists.1 this

theorem findSome_sound {α β : Type} {l : List α} {f : α → Option β} {t : β} (h : l.findSome? f = some t) :
    ∃ x ∈ l, f x = some t := by
  obtain ⟨l₁, a, l₂, rfl, ha, -⟩ := List.findSome?_eq_some_iff.1 h
  exact ⟨a, by simp, ha⟩

theorem extract_all {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → ∀ c ∈ tables adj k nt,
    (∃ t, extract adj k nt c = some t) ∧
      ∀ t, extract adj k nt c = some t → PTD adj nt k t ∧ DomC (t.char nt.bag) c
  | .leaf, _, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    refine ⟨⟨_, rfl⟩, ?_⟩
    intro t ht
    simp only [extract, Option.some.injEq] at ht
    subst ht
    refine ⟨ptd_leaf adj k, ?_⟩
    have := char_leaf (adj := adj) (k := k) (.node ∅ []) (ptd_leaf adj k)
    simp only [NT.bag]
    rw [this]
    exact CT.DomC.refl _
  | .forget x c, hg, hW, q, hq => by
    have hmem := hq
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hmem
    obtain ⟨q0, hq0, hq0e⟩ := hmem
    have key : ∀ q1 t0, PTD adj c k t0 → DomC (t0.char c.bag) q1 → CT.forgetC x q1 = q →
        PTD adj (.forget x c) k t0 ∧ DomC (t0.char (NT.forget x c).bag) q := by
      intro q1 t0 ht0 hd he
      refine ⟨ht0, ?_⟩
      simp only [NT.bag]
      rw [char_forget c.bag x t0 ht0.1.conn, ← he]
      exact forgetC_mono x hd
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨t0, ht0⟩, -⟩ := extract_all hs hg.2 hW q0 hq0
      refine findSome_exists (x := q0) hq0 (t := t0) ?_
      simp [hq0e, ht0]
    · intro t ht
      simp only [extract] at ht
      obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
      by_cases he : CT.forgetC x q1 = q
      · simp only [he, if_true] at hf
        obtain ⟨-, hsp⟩ := extract_all hs hg.2 hW q1 hq1
        obtain ⟨h1, h2⟩ := hsp t hf
        exact key q1 t h1 h2 he
      · simp [he] at hf
  | .join a b, hg, hW, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    have hmem := hq
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hmem
    obtain ⟨ca, hca, cb, hcb, hq'⟩ := hmem
    -- the step, for any pair of entries
    have step : ∀ ca cb ta tb, ca ∈ tables adj k a → cb ∈ tables adj k b → PTD adj a k ta →
        DomC (ta.char a.bag) ca → PTD adj b k tb → DomC (tb.char b.bag) cb → q ∈ CT.joinC (k + 1) ca cb →
        ∃ t, realJoin (k + 1) a.bag ta tb q = some t ∧ PTD adj (.join a b) k t ∧
          DomC (t.char (NT.join a b).bag) q := by
      intro ca cb ta tb _ _ hta hda htb hdb hqq
      rw [← hab] at hdb
      exact realJoin_spec hg hta htb hda hdb hqq
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨ta, hta⟩, -⟩ := extract_all hs hga hWa ca hca
      obtain ⟨⟨tb, htb⟩, -⟩ := extract_all hs hgb hWb cb hcb
      obtain ⟨-, hspa⟩ := extract_all hs hga hWa ca hca
      obtain ⟨-, hspb⟩ := extract_all hs hgb hWb cb hcb
      obtain ⟨pa, da⟩ := hspa ta hta
      obtain ⟨pb, db⟩ := hspb tb htb
      obtain ⟨t, ht, -⟩ := step ca cb ta tb hca hcb pa da pb db hq'
      have inner : ∃ t', (tables adj k b).findSome? (fun cb => if q ∈ CT.joinC (k + 1) ca cb then
          (extract adj k a ca).bind (fun ta => (extract adj k b cb).bind (fun tb =>
            realJoin (k + 1) a.bag ta tb q)) else none) = some t' := by
        refine findSome_exists (x := cb) hcb (t := t) ?_
        simp [hq', hta, htb, ht]
      obtain ⟨t', ht'⟩ := inner
      refine findSome_exists (x := ca) hca (t := t') ?_
      simpa [extract] using ht'
    · intro t ht
      simp only [extract] at ht
      obtain ⟨ca1, hca1, hf⟩ := findSome_sound ht
      obtain ⟨cb1, hcb1, hf'⟩ := findSome_sound hf
      by_cases he : q ∈ CT.joinC (k + 1) ca1 cb1
      · simp only [he, if_true] at hf'
        obtain ⟨-, hspa⟩ := extract_all hs hga hWa ca1 hca1
        obtain ⟨-, hspb⟩ := extract_all hs hgb hWb cb1 hcb1
        rcases hea : extract adj k a ca1 with _ | ta
        · simp [hea] at hf'
        rcases heb : extract adj k b cb1 with _ | tb
        · simp [hea, heb] at hf'
        simp only [hea, heb, Option.bind_some] at hf'
        obtain ⟨pa, da⟩ := hspa ta hea
        obtain ⟨pb, db⟩ := hspb tb heb
        obtain ⟨t2, ht2, h1, h2⟩ := step ca1 cb1 ta tb hca1 hcb1 pa da pb db he
        rw [ht2] at hf'
        cases hf'
        exact ⟨h1, h2⟩
      · simp [he] at hf'
  | .intro v c, hg, hW, q, hq => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hvW : v ∈ W := hW (Finset.mem_insert_self _ _)
    have hsym : ∀ u ∈ c.under, adj u v = true → adj v u = true := by
      intro u hu h
      rw [← hs u (hWc hu) v hvW]; exact h
    have hmem := hq
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hmem
    obtain ⟨q0, hq0, hq'⟩ := hmem
    have step : ∀ q0 t0, q0 ∈ tables adj k c → PTD adj c k t0 → DomC (t0.char c.bag) q0 →
        q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q0 →
        ∃ t, realIntro (k + 1) v (nbrs adj v c.bag) c.bag t0 q = some t ∧ PTD adj (.intro v c) k t ∧
          DomC (t.char (NT.intro v c).bag) q := by
      intro q0 t0 _ ht0 hd hqq
      exact realIntro_spec hg hsym ht0 hd hqq
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨t0, ht0⟩, hsp⟩ := extract_all hs hgc hWc q0 hq0
      obtain ⟨p0, d0⟩ := hsp t0 ht0
      obtain ⟨t, ht, -⟩ := step q0 t0 hq0 p0 d0 hq'
      refine findSome_exists (x := q0) hq0 (t := t) ?_
      simp [hq', ht0, ht]
    · intro t ht
      simp only [extract] at ht
      obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
      by_cases he : q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q1
      · simp only [he, if_true] at hf
        obtain ⟨-, hsp⟩ := extract_all hs hgc hWc q1 hq1
        rcases hea : extract adj k c q1 with _ | t0
        · simp [hea] at hf
        simp only [hea, Option.bind_some] at hf
        obtain ⟨p0, d0⟩ := hsp t0 hea
        obtain ⟨t2, ht2, h1, h2⟩ := step q1 t0 hq1 p0 d0 he
        rw [ht2] at hf
        cases hf
        exact ⟨h1, h2⟩
      · simp [he] at hf

/-- **Soundness = correctness of extraction.** -/
theorem extract_spec {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) : ∀ c ∈ tables adj k nt,
    ∃ t, extract adj k nt c = some t ∧ PTD adj nt k t ∧ DomC (t.char nt.bag) c := by
  intro c hc
  obtain ⟨⟨t, ht⟩, hsp⟩ := extract_all hs hg hW c hc
  exact ⟨t, ht, hsp t ht⟩

end Lax689794Proofs.Chars

end

end SourceModule42

-- Lax689794Proofs.Chars.TablesJoin
section SourceModule43

/-!
# `joinC` preserves well-formedness (work package C6a, part 1)

`joinC_wf : Wf B kmax a → Wf B kmax b → c ∈ joinC kmax a b → Wf B kmax c`.

The shape of a join option is the shape of `a` (labels, vertex sets, leaf-ness are unchanged; only the run sequences
change), so `Good`/`Conn` transport along the relation `JR`; the run sequences are `τ` of ring sums minus `|S|`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## ring sums -/

theorem pathSums_prop : ∀ (n : ℕ) (a b c : List ℕ), a.length + b.length = n → c ∈ pathSums a b →
    c ≠ [] ∧ ∀ e ∈ c, ∃ x ∈ a, ∃ y ∈ b, e = x + y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn hc
    cases a with
    | nil => simp at hc
    | cons x a =>
      cases b with
      | nil => simp at hc
      | cons y b =>
        simp only [List.length_cons] at hn
        rcases mem_pathSums_cons_cons.mp hc with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          simp at he; subst he
          exact ⟨x, by simp, y, by simp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨x, by simp, y, by simp, rfl⟩
          · rcases hp with hp | hp | hp
            · obtain ⟨-, h⟩ := ih (a.length + (y :: b).length) (by simp only [List.length_cons]; omega) a (y :: b) p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', hy', rfl⟩
            · obtain ⟨-, h⟩ := ih ((x :: a).length + b.length) (by simp only [List.length_cons]; omega) (x :: a) b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', hx', y', by simp [hy'], rfl⟩
            · obtain ⟨-, h⟩ := ih (a.length + b.length) (by omega) a b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

theorem pathSums_single {x y : ℕ} {c : List ℕ} (h : c ∈ pathSums [x] [y]) : c = [x + y] := by
  rcases mem_pathSums_cons_cons.mp h with ⟨-, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rfl
  · simp at hp

/-- The typical ring sums: non-empty, typical, entries are sums; singletons give a singleton. -/
theorem ringTyp_prop {a b d : List ℕ} (hd : d ∈ ringTyp a b) :
    d ≠ [] ∧ typical d = d ∧ (∀ e ∈ d, ∃ x ∈ a, ∃ y ∈ b, e = x + y) ∧
      (∀ x y, a = [x] → b = [y] → d = [x + y]) := by
  unfold ringTyp at hd
  rw [Finset.mem_image] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  obtain ⟨hne, hsum⟩ := pathSums_prop _ a b p rfl hp
  refine ⟨typical_ne_nil hne, typical_typical p, ?_, ?_⟩
  · intro e he; exact hsum e (mem_of_mem_typical he)
  · rintro x y rfl rfl
    rw [pathSums_single hp, typical_singleton]

/-! ## the shape relation -/

/-- `c` has the shape of `k`: same label, same vertices, leaf iff leaf. -/
def JR (k c : CT) : Prop := c.S = k.S ∧ verts c = verts k ∧ (c.kids = [] ↔ k.kids = [])

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right t b hb
      exact ⟨a, by simp [ha], hr⟩

theorem forall₂_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    (hR : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.Pairwise P → l'.Pairwise P'
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := a') h t, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y' hy' => ?_, forall₂_pairwise hR t hp.2⟩
    obtain ⟨y, hy, hry⟩ := forall₂_mem_right t y' hy'
    exact hR _ _ _ _ h hry (hp.1 y hy)

theorem key_of_JR (S : Finset ℕ) {k c : CT} (h : JR k c) : key S c = key S k := by
  unfold key; rw [h.2.1]

theorem kidsConn_transport {S : Finset ℕ} {ks kk : List CT} (hF : List.Forall₂ JR ks kk) (hc : ConnL kk)
    (h : KidsConn S ks) : KidsConn S kk := by
  refine ⟨hc, ?_, ?_⟩
  · intro c hcm u hu huc
    obtain ⟨k, hk, hr⟩ := forall₂_mem_right hF c hcm
    rw [hr.2.1] at huc
    rw [hr.1]
    exact h.2.1 k hk u hu huc
  · refine forall₂_pairwise ?_ hF h.2.2
    intro a b a' b' ha hb hab u hu1 hu2
    rw [ha.2.1] at hu1; rw [hb.2.1] at hu2
    exact hab u hu1 hu2

theorem vertsL_of_forall₂ {ks kk : List CT} (hF : List.Forall₂ JR ks kk) : vertsL kk = vertsL ks := by
  induction hF with
  | nil => rfl
  | cons h _ ih => rw [vertsL, vertsL, h.2.1, ih]

/-! ## the main induction -/

mutual
theorem joinC_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (a b c : CT), Good B a → Good B b → c ∈ joinC kmax a b →
    Good B c ∧ JR a c ∧ maxEntry c ≤ kmax ∧ (Conn a → Conn c)
  | node S y ks, node S' y' ks', c, ha, hb, hc => by
    rw [joinC] at hc
    split_ifs at hc with hcond
    · obtain ⟨rfl, hlen⟩ := hcond
      rw [List.mem_flatMap] at hc
      obtain ⟨kk, hkk, hc⟩ := hc
      rw [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd
      obtain ⟨⟨d0, hd0, rfl⟩, hdk⟩ := hd
      rw [mem_ringTypList] at hd0
      obtain ⟨hGa1, hGa2, hGa3, hGa4, hGa5, hGa6, hGa7, hGa8, hGa9⟩ := ha
      obtain ⟨hGb1, hGb2, hGb3, hGb4, hGb5, hGb6, hGb7, hGb8, hGb9⟩ := hb
      obtain ⟨hne0, hty0, hsum0, hsing⟩ := ringTyp_prop hd0
      obtain ⟨hGK, hF, hbK, hCK⟩ := joinKids_aux_rec B kmax ks ks' kk hGa9 hGb9 hkk
      have hge : ∀ e ∈ d0, 2 * S.card ≤ e := by
        intro e he
        obtain ⟨x, hx, z, hz, rfl⟩ := hsum0 e he
        have := hGa4 x hx; have := hGb4 z hz; omega
      have hlenkk : kk.length = ks.length := (hF.length_eq).symm
      refine ⟨⟨hGa1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGK⟩, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
      · rw [typical_map_sub d0 S.card (fun e he => by have := hge e he; omega), hty0]
      · simpa using hne0
      · intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := hge z hz; omega
      · intro hkk0
        have hks0 : ks = [] := List.length_eq_zero_iff.1 (by rw [← hlenkk, hkk0]; rfl)
        have hks0' : ks' = [] := List.length_eq_zero_iff.1 (by rw [← hlen, hks0]; rfl)
        have h1 := hGa5 hks0
        have h2 := hGb5 hks0'
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
        obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 h2
        rw [hsing x z rfl rfl]
        simp
      · intro k hk hkl
        obtain ⟨k0, hk0, hr⟩ := forall₂_mem_right hF k hk
        rw [hr.1]
        exact hGa6 k0 hk0 (hr.2.2.1 hkl)
      · intro k hkk
        obtain ⟨k0, l, hr, hl, rfl⟩ := List.forall₂_cons_right_iff.1 (hkk ▸ hF)
        rw [hr.1]
        exact hGa7 k0 (by rw [List.forall₂_nil_right_iff.1 hl])
      · exact forall₂_pairwise (P := fun a b => key S a < key S b) (fun a b a' b' ha hb h => by
          rw [key_of_JR S ha, key_of_JR S hb]; exact h) hF hGa8
      · rw [verts, verts, vertsL_of_forall₂ hF]
      · show kk = [] ↔ ks = []
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlenkk]
      · rw [maxEntry_le_iff]
        refine ⟨?_, hbK⟩
        intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := List.all_eq_true.1 hdk (z - S.card) (List.mem_map.2 ⟨z, hz, rfl⟩)
        simpa using this
      · intro hcn
        exact kidsConn_transport hF (hCK hcn.1) hcn
    · simp at hc
theorem joinKids_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (ks ks' kk : List CT), GoodL B ks → GoodL B ks' →
    kk ∈ joinKids kmax ks ks' →
    GoodL B kk ∧ List.Forall₂ JR ks kk ∧ (∀ k ∈ kk, maxEntry k ≤ kmax) ∧ (ConnL ks → ConnL kk)
  | [], [], kk, _, _, h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h
    exact ⟨trivial, List.Forall₂.nil, by simp, fun _ => trivial⟩
  | [], _ :: _, kk, _, _, h => by simp [joinKids] at h
  | _ :: _, [], kk, _, _, h => by simp [joinKids] at h
  | k :: ks, k' :: ks', kk, ha, hb, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, l, hl, rfl⟩ := h
    obtain ⟨hg1, hj1, hm1, hcn1⟩ := joinC_aux_rec B kmax k k' c ha.1 hb.1 hc
    obtain ⟨hg2, hj2, hm2, hcn2⟩ := joinKids_aux_rec B kmax ks ks' l ha.2 hb.2 hl
    refine ⟨⟨hg1, hg2⟩, List.Forall₂.cons hj1 hj2, ?_, fun hcn => ⟨hcn1 hcn.1, hcn2 hcn.2⟩⟩
    intro k'' hk''
    rcases List.mem_cons.1 hk'' with rfl | hk''
    · exact hm1
    · exact hm2 _ hk''
end

theorem joinC_aux_pair : (type_of% @joinC_aux_rec) ∧ (type_of% @joinKids_aux_rec) :=
  ⟨@joinC_aux_rec, @joinKids_aux_rec⟩

theorem joinC_aux : type_of% @joinC_aux_rec := joinC_aux_pair.1

/-- **`joinC` preserves well-formedness.** -/
theorem joinC_wf {B : Finset ℕ} {kmax : ℕ} {a b c : CT} (ha : Wf B kmax a) (hb : Wf B kmax b)
    (hc : c ∈ joinC kmax a b) : Wf B kmax c := by
  obtain ⟨g, j, m, cn⟩ := joinC_aux B kmax a b c ha.good hb.good hc
  exact ⟨j.2.1.trans ha.verts_eq, g, cn ha.conn, m⟩

end CT

end Lax689794Proofs.Chars

end SourceModule43

-- Lax689794Proofs.Fun.Defs
section SourceModule44

namespace Lax689794Proofs.Fun

/-- Every natural a run produces is at most `(largest input natural + cost + 2)^2`. -/
def Fits (B : ℕ) (v : Val) (c : ℕ) : Prop := (v.maxNat + c + 2) ^ 2 < B

end Lax689794Proofs.Fun

end SourceModule44

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

@[simp] theorem mx_nat (n : ℕ) : mx n = n := by rfl

@[simp] theorem mx_nil : mx ([] : List α) = 0 := by rfl

theorem mx_cons (a : α) (l : List α) : mx (a :: l) = max (mx a) (mx l) := rfl

theorem mx_list_le {l : List α} {M : ℕ} : mx l ≤ M ↔ ∀ a ∈ l, mx a ≤ M := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mx_cons, ih]

theorem mx_finset_le {S : Finset ℕ} {M : ℕ} : mx S ≤ M ↔ ∀ a ∈ S, a ≤ M := by
  have : mx S = mx (S.sort (· ≤ ·)) := rfl
  rw [this, mx_list_le]; simp

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.refl (Δ : ℕ → Option Tm) : Δ ⊑ Δ := fun _ _ h => h

theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

/-- Union of two tables; the left one has priority. -/
def orElseΔ (Δ₁ Δ₂ : ℕ → Option Tm) : ℕ → Option Tm := fun f => (Δ₁ f).or (Δ₂ f)

theorem Ext.orElse_left (Δ₁ Δ₂ : ℕ → Option Tm) : Δ₁ ⊑ orElseΔ Δ₁ Δ₂ := by
  intro f b h; simp [orElseΔ, h]

theorem Ext.orElse_right {Δ₁ Δ₂ : ℕ → Option Tm} (hd : ∀ f b, Δ₂ f = some b → Δ₁ f = none) :
    Δ₂ ⊑ orElseΔ Δ₁ Δ₂ := by
  intro f b h; simp [orElseΔ, hd f b h, h]

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem Ext.layer_mono {base : ℕ → Option Tm} {lo : ℕ} {tbl tbl' : ℕ → Option Tm} (h : tbl ⊑ tbl') :
    layerΔ base lo tbl ⊑ layerΔ base lo tbl' := by
  intro f b hf
  by_cases hlo : lo ≤ f
  · simp only [layerΔ, hlo, if_true] at hf ⊢; exact h f b hf
  · simpa [layerΔ, hlo] using hf

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem mul {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m * n < B) (hv : v = .nat (m * n)) :
    EvLe Δ B ρ (.mul a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .mul e₁ e₂ hm⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_nth : Δ fNth = some nthTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem flatMap_runs (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g))
      ((l.map (fun a => cf a + 10 * (g a).length + 20)).sum + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := append_runs hΔ B (g a) (l.flatMap g)
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10712_6 ?hrun10712_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle_v ?hft10712_8 ?hargs10712_8 ?hrun10712_8);
       (on_goal 8 => apply EvLe.var); (on_goal 7 => rfl); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs10712_21 ?hrun10712_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp; omega

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_insertS : Δ fInsertS = some insertSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInsertS by decide)]; rfl

theorem Δ_eraseS : Δ fEraseS = some eraseSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fEraseS by decide)]; rfl

theorem Δ_unionS : Δ fUnionS = some unionSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fUnionS by decide)]; rfl

theorem Δ_diffS : Δ fDiffS = some diffSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fDiffS by decide)]; rfl

theorem Δ_subsetS : Δ fSubsetS = some subsetSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fSubsetS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

/-- `a ∈ xs`, scanning a sorted list only up to the first element `≥ a`. -/
def memL (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if a < x then false else if a = x then true else memL a xs

def insertL (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a < x then a :: x :: xs else if a = x then x :: xs else x :: insertL a xs

def eraseL (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if a < x then x :: xs else if a = x then xs else x :: eraseL a xs

def unionL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionL xs (y :: ys) else if y < x then y :: unionL (x :: xs) ys else x :: unionL xs ys
termination_by xs ys => xs.length + ys.length

def diffL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: diffL xs (y :: ys) else if y < x then diffL (x :: xs) ys else diffL xs ys
termination_by xs ys => xs.length + ys.length

def subsetL : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then false else if y < x then subsetL (x :: xs) ys else subsetL xs ys
termination_by xs ys => xs.length + ys.length

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem unionL_runs (xs ys : List ℕ) :
    Runs Δ' B fUnionS [toVal xs, toVal ys] (toVal (unionL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction unionL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6448_25 ?hrun6448_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6594_35 ?hrun6594_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6740_35 ?hrun6740_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem diffL_runs (xs ys : List ℕ) :
    Runs Δ' B fDiffS [toVal xs, toVal ys] (toVal (diffL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction diffL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs8071_25 ?hrun8071_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8216_32 ?hrun8216_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8361_32 ?hrun8361_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem subsetL_runs (hB : 1 < B) (xs ys : List ℕ) :
    Runs Δ' B fSubsetS [toVal xs, toVal ys] (toVal (subsetL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction subsetL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case3 x xs y ys hxy =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
    · simp
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9017_32 ?hrun9017_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9164_32 ?hrun9164_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem insertL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal xs] (toVal (insertL a xs)) (40 * xs.length + 20) := by
  fun_induction insertL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs9754_27 ?hrun9754_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem eraseL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fEraseS [toVal a, toVal xs] (toVal (eraseL a xs)) (40 * xs.length + 20) := by
  fun_induction eraseL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.var; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.snd; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs10336_27 ?hrun10336_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

end proofs

theorem diffL_sublist (xs ys : List ℕ) : (diffL xs ys).Sublist xs := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => exact ih.cons_cons _
  | case4 x xs y ys hxy hyx ih => exact ih
  | case5 x xs y ys hxy hyx ih => exact ih.trans (List.sublist_cons_self _ _)

theorem mem_diffL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (a : ℕ) :
    a ∈ diffL xs ys ↔ a ∈ xs ∧ a ∉ ys := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [List.mem_cons, ih hx'.2 hy]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case4 x xs y ys hxy hyx ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)

theorem subsetL_iff (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    subsetL xs ys = true ↔ ∀ a ∈ xs, a ∈ ys := by
  fun_induction subsetL xs ys with
  | case1 ys => simp
  | case2 x xs =>
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd (h x (by simp)) (by simp)
  | case3 x xs y ys hxy =>
    have hy' := List.pairwise_cons.mp hy
    simp only [Bool.false_eq_true, false_iff, not_forall]
    refine ⟨x, List.mem_cons_self .., fun h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := hy'.1 x h; omega
  | case4 x xs y ys hxy hyx ih =>
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    constructor
    · intro h a ha; exact List.mem_cons_of_mem _ (h a ha)
    · intro h a ha
      rcases List.mem_cons.mp (h a ha) with e | h'
      · exfalso
        rcases List.mem_cons.mp ha with e' | ha'
        · omega
        · have := (List.pairwise_cons.mp hx).1 a ha'; omega
      · exact h'
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    constructor
    · intro h a ha
      rcases List.mem_cons.mp ha with e | ha'
      · subst e; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h a ha')
    · intro h a ha
      rcases List.mem_cons.mp (h a (List.mem_cons_of_mem _ ha)) with e | h'
      · exfalso; have := hx'.1 a ha; omega
      · exact h'

theorem mem_insertL (a : ℕ) (xs : List ℕ) (b : ℕ) : b ∈ insertL a xs ↔ b = a ∨ b ∈ xs := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h => simp
  | case3 => simp
  | case4 x xs h1 h2 ih => simp [ih]; tauto

theorem sorted_insertL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) : (insertL a xs).Pairwise (· < ·) := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hx⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · have := hx'.1 b hb; omega
  | case3 => simpa using hx
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    have := ih hx'.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, this⟩
    have hb' : b = a ∨ b ∈ xs := (mem_insertL a xs b).mp hb
    rcases hb' with rfl | hb'
    · omega
    · exact hx'.1 b hb'

theorem eraseL_sublist (a : ℕ) (xs : List ℕ) : (eraseL a xs).Sublist xs := by
  fun_induction eraseL a xs with
  | case1 => simp
  | case2 x xs h => exact List.Sublist.refl _
  | case3 => exact List.sublist_cons_self _ _
  | case4 x xs h1 h2 ih => exact ih.cons_cons _

theorem mem_eraseL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) (b : ℕ) :
    b ∈ eraseL a xs ↔ b ∈ xs ∧ b ≠ a := by
  fun_induction eraseL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    simp only [List.mem_cons]
    constructor
    · intro hb; refine ⟨hb, ?_⟩
      rcases hb with rfl | hb
      · omega
      · have := hx'.1 b hb; omega
    · exact fun h => h.1
  | case3 =>
    have hx' := List.pairwise_cons.mp hx
    simp only [List.mem_cons]
    constructor
    · intro hb; exact ⟨Or.inr hb, fun e => by subst e; exact absurd (hx'.1 _ hb) (lt_irrefl _)⟩
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.mem_cons, ih hx'.2, List.mem_cons]
    constructor
    · rintro (rfl | ⟨h, hne⟩)
      · exact ⟨Or.inl rfl, fun e => h2 e.symm⟩
      · exact ⟨Or.inr h, hne⟩
    · rintro ⟨h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hne⟩

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

theorem toVal_sort_mem (S : Finset ℕ) (a : ℕ) : a ∈ S.sort (· ≤ ·) ↔ a ∈ S := Finset.mem_sort _

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem sdiff_runs (S T : Finset ℕ) :
    Runs Δ' B fDiffS [toVal S, toVal T] (toVal (S \ T)) (60 * (S.card + T.card) + 20) := by
  have h := diffL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S \ T) = toVal (diffL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (diffL_sublist _ _))
      (fun a => by simp [mem_diffL _ _ (sorted_sort S) (sorted_sort T)])
  rw [e]; exact h

theorem subset_runs (hB : 1 < B) (S T : Finset ℕ) (b : Bool) (hb : b = true ↔ S ⊆ T) :
    Runs Δ' B fSubsetS [toVal S, toVal T] (toVal b) (60 * (S.card + T.card) + 20) := by
  have h := subsetL_runs hΔ B hB (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : subsetL (S.sort (· ≤ ·)) (T.sort (· ≤ ·)) = b := by
    have h1 := subsetL_iff _ _ (sorted_sort S) (sorted_sort T)
    simp only [toVal_sort_mem] at h1
    exact Bool.eq_iff_iff.mpr (h1.trans (by rw [hb, Finset.subset_iff]))
  rw [e] at h; exact h

theorem insert_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal S] (toVal (insert a S)) (40 * S.card + 20) := by
  have h := insertL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (insert a S) = toVal (insertL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_insertL _ _ (sorted_sort S))
      (fun b => by simp [mem_insertL])
  rw [e]; exact h

theorem erase_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fEraseS [toVal a, toVal S] (toVal (S.erase a)) (40 * S.card + 20) := by
  have h := eraseL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (S.erase a) = toVal (eraseL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (eraseL_sublist _ _))
      (fun b => by simp [mem_eraseL _ _ (sorted_sort S), and_comm])
  rw [e]; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

section

set_option linter.unusedSectionVars false

namespace Lax689794Proofs.Fun

open ToVal

/-- `f` is computed by the function `fid` of the table, within cost `cost a`, on every `a` with `P a`. -/
def Embeds {α β : Type} [ToVal α] [ToVal β] (Δ : ℕ → Option Tm) (fid : ℕ) (P : α → Prop) (f : α → β)
    (cost : α → ℕ) : Prop :=
  ∀ (B : ℕ) (a : α), P a → Fits B (toVal a) (cost a) → Runs Δ B fid [toVal a] (toVal (f a)) (cost a)

/-! ### `Fits` -/

theorem Fits.cost_lt {B : ℕ} {v : Val} {c : ℕ} (h : Fits B v c) : c + 3 < B := by
  have h1 : (v.maxNat + c + 2) ^ 2 ≥ c + 3 := by nlinarith [Nat.zero_le v.maxNat, Nat.zero_le c]
  have h' : (v.maxNat + c + 2) ^ 2 < B := h
  omega

/-! ### term-level embeddings -/

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Fun.E1Seq
section SourceModule51

/-!
# E1 (layer A): the typical-sequence stack algorithm and `domB` as F-functions

Ids `128 …`.  `inR`, `allInR`, `cut`, `push`, `typical`, `domB` (the lattice-path recursion, exponential in the length
exactly as the Lean function).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1A

open ToVal Lib1 Lax689794Proofs.Seq

/-- layer A of the E1 table -/
def Δ : ℕ → Option Tm := layerΔ Lib.Δ 128 tbl

end E1A

end Lax689794Proofs.Fun

end SourceModule51

-- Lax689794Proofs.Fun.E1
section SourceModule55

/-! ### `Lax689794Proofs.Fun.E1Wit` -/

section

/-!
# E1 (layer B): `witnesses` (the witness positions of the typical sequence)

Ids `137 …`: `allInRP`, `wpush`, `witnessesAux`, `sndF`, `witnesses`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1B

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars E1A

/-- layer B of the E1 table -/
def Δ : ℕ → Option Tm := layerΔ E1A.Δ 137 tbl

end E1B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Lat` -/

section

/-!
# E1 (layer C): the lattice dynamic programme `latticeStates` / `ringTypList`

Ids `142 …`.  The functions are the Lean ones (`dedupKey`, `cellOf`, `rowCells`, `latticeRows`, `latticeStates`,
`ringTypList`); the cost is stated in terms of the bounds `4^(L₁+L₂+1)` (number of states of a cell,
`Size/Lattice.lean`) and `2(L₁+L₂)+1` (length of a state's typical sequence), `L₁, L₂` bounding the entries of `a`, `b`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1C

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B

/-- layer C of the E1 table -/
def Δ : ℕ → Option Tm := layerΔ E1B.Δ 142 tbl

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

end E1C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Path` -/

section

/-!
# E1 (layer D): `findPath`

Ids `154 …`: `subC`, `predDom`, `findPath`, and the pair-argument form `findPathP`.
`findPath sa sb c want` = the first state of `latticeStates sa sb` (in DP order) whose `τ`-sum, minus `c`, is dominated by
`want` (`domB`), returning its lattice path.  Cost: the lattice DP plus (number of states) × (a `domB` run, exponential in
the length of the state's sequence plus `|want|`, exactly as in Lean).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1D

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B E1C

/-- layer D (= the whole E1 table, ids `128 … 157`) -/
def Δ : ℕ → Option Tm := layerΔ E1C.Δ 154 tbl

abbrev size : ℕ := 158

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 158 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h154 : 154 ≤ f := by omega
    simp only [h154, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

section

/-!
# E1: the table `e1Tbl` (ids `128 … 157`) and the `Embeds` statements of the sequence layer

`e1Tbl : ℕ → Option Tm` has the functions of layers A–D of `E1Seq / E1Wit / E1Lat / E1Path`;
`e1Δ = Lib.extend e1Tbl = layerΔ Lib.Δ 128 e1Tbl`.  Every `Runs`/`Embeds` theorem of E1 is stated for an arbitrary
extension `Δ'` of the layer table of the file it lives in; `E1.ext : E1D.Δ ⊑ e1Δ` (and hence, by `Ext.trans`, every
layer's table is contained in `e1Δ` and in any larger assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl …)`, see
`E1.ext_orElse_left`).

| function | id | file | `Runs` lemma (cost) | unary `Embeds` |
|---|---|---|---|---|
| `Seq.typical` | `fTypical = 134` | `E1Seq` | `typical_runs` `110 (n+1)^3` | `embeds_typical`, `embeds_typical_os` (`osCost 3`) |
| `Seq.cut`, `Seq.push` | `130`, `131` (`132`: `foldl` convention) | `E1Seq` | `cut_runs` `60 (n+1)^2`, `push_runs` `80 (n+1)^2` | — |
| `Seq.domB` | `fDomB = 135` (`fDomBP = 136`, pair) | `E1Seq` | `domB_runs` `60·3^(|a|+|b|)` (exponential, as the Lean recursion) | `embeds_domB` |
| `Chars.witnesses` (`wpush`, `witnessesAux`) | `fWitnesses = 141` (`138`, `139`) | `E1Wit` | `witnesses_runs` `150 (n+1)^3` | `embeds_witnesses`, `_os` |
| `Chars.dedupKey`, `cellOf`, `rowCells`, `latticeRows` | `144, 146, 147, 148` | `E1Lat` | `dedupKey_runs`, `cellOf_runs`, `rowCells_runs`, `latRows_runs` | — |
| `Chars.latticeStates` | `fLatticeStates = 150` | `E1Lat` | `latticeStates_runs` | — |
| `CT.ringTypList` | `fRingTypList = 152` (`fRingTypListP = 153`, pair) | `E1Lat` | `ringTypList_runs` `6000 (|a|+1)(|b|+1)(4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2`, entries `≤ L₁, L₂` | `embeds_ringTypList` (`ringCost`, `L = maxOf`) |
| `Chars.findPath` | `fFindPath = 156` (`fFindPathP = 157`, 4-tuple) | `E1Path` | `findPath_runs` (lattice DP + `4^(L+1)` many `domB`s) | `embeds_findPath` (`findPathCost`) |
-/

namespace Lax689794Proofs.Fun

namespace E1

theorem e1Tbl_lt {f : ℕ} {b : Tm} (h : e1Tbl f = some b) : f < 158 := by
  by_contra hf
  have : 154 ≤ f := by omega
  simp only [e1Tbl, this, if_true] at h
  have h2 : E1D.Δ f = some b := by
    simp [E1D.Δ, layerΔ, this, h]
  have := E1D.Δ_lt h2
  simp [E1D.size] at this
  omega

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end E1

end Lax689794Proofs.Fun

end

end SourceModule55

-- Lax689794Proofs.Wrap.NiceSize
section SourceModule56

namespace Lax689794Proofs.Trees.RT

mutual
/-- The number of leaves of a rooted tree. -/
def nleaves : RT → ℕ
  | node _ ks => if ks = [] then 1 else nleavesL ks
def nleavesL : List RT → ℕ
  | [] => 0
  | k :: ks => nleaves k + nleavesL ks
end

theorem sizeL_eq : ∀ ks : List RT, sizeL ks = (ks.map size).sum
  | [] => rfl
  | k :: ks => by simp [sizeL, sizeL_eq ks]

theorem nleavesL_eq : ∀ ks : List RT, nleavesL ks = (ks.map nleaves).sum
  | [] => rfl
  | k :: ks => by simp [nleavesL, nleavesL_eq ks]

theorem size_node (X : Finset ℕ) (ks : List RT) : size (.node X ks) = 1 + (ks.map size).sum := by
  simp [size, sizeL_eq]

theorem nleaves_node_nil (X : Finset ℕ) : nleaves (.node X []) = 1 := by simp [nleaves]

theorem nleaves_node_cons (X : Finset ℕ) (k : RT) (ks : List RT) :
    nleaves (.node X (k :: ks)) = ((k :: ks).map nleaves).sum := by
  simp [nleaves, nleavesL_eq]

theorem size_pos (t : RT) : 0 < t.size := by
  cases t; simp [size_node]

theorem nleaves_le_size : ∀ t : RT, t.nleaves ≤ t.size := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rcases ks with _ | ⟨k, ks'⟩
    · simp [nleaves_node_nil, size_node]
    · rw [nleaves_node_cons, size_node]
      have : ((k :: ks').map nleaves).sum ≤ ((k :: ks').map size).sum :=
        List.sum_le_sum (fun i hi => ih i hi)
      omega

theorem sub_verts {X : Finset ℕ} {ks : List RT} {k : RT} (hk : k ∈ ks) : k.verts ⊆ (RT.node X ks).verts := by
  intro u hu
  rw [RT.verts_node]
  exact Or.inr ⟨k, hk, hu⟩

theorem rootBag_sub_verts (t : RT) : t.rootBag ⊆ t.verts := by
  intro u hu
  rw [mem_verts_iff]
  exact ⟨_, root_mem_bags t, hu⟩

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

/-- the number of nodes of `niceOf` of a tree with kids -/
theorem niceOf_size_cons (X : Finset ℕ) (k : RT) (ks : List RT) :
    (niceOf (.node X (k :: ks))).size + 1 =
      ((k :: ks).map (fun k' => (conv X (niceOf k')).size + 1)).sum := by
  rw [niceOf_node]
  simp only [List.map_cons]
  have hf : ∀ k' ∈ k :: ks, ((conv X (niceOf k')).Wf ∧ (conv X (niceOf k')).bag = X) := by
    intro k' hk'
    obtain ⟨c1, c2, -⟩ := conv_spec X (niceOf k') (niceOf_facts k').1
    exact ⟨c1, c2⟩
  obtain ⟨-, -, -, -, h5⟩ := fold_spec (ks.map (fun k' => conv X (niceOf k'))) (conv X (niceOf k))
    (hf k (by simp)).1 (by
      intro s hs
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hs
      exact ⟨(hf k' (List.mem_cons_of_mem _ hk')).1, by
        rw [(hf k' (List.mem_cons_of_mem _ hk')).2, (hf k (by simp)).2]⟩)
  rw [h5]
  simp only [List.map_map, Function.comp_def]
  have : ∀ l : List RT, (l.map (fun k' => (conv X (niceOf k')).size + 1)).sum =
      (l.map (fun k' => (conv X (niceOf k')).size)).sum + l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  simp only [List.length_map, List.sum_cons, this]
  omega

theorem niceOf_size_nil (X : Finset ℕ) : (niceOf (.node X [])).size = 1 + X.card := by
  rw [niceOf_node]
  simp only [List.map_nil]
  obtain ⟨-, -, -, -, -, -, i7⟩ := introMany_spec (X.sort (· ≤ ·)) .leaf (Finset.sort_nodup _ _)
    (fun x _ => by simp) trivial
  rw [i7, Finset.length_sort]; simp [NT.size]

/-- the size of the converted kid -/
theorem conv_size_kid (X : Finset ℕ) (k : RT) :
    (conv X (niceOf k)).size = (niceOf k).size + (k.rootBag \ X).card + (X \ k.rootBag).card := by
  obtain ⟨a1, a2, -⟩ := niceOf_facts k
  obtain ⟨-, -, -, -, -, -, c7⟩ := conv_spec X (niceOf k) a1
  rw [c7, a2]

end Lax689794Proofs.Chars

end SourceModule56

-- Lax689794Proofs.Wrap.NiceSizeConn
section SourceModule57

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem sum_card_le {X V : Finset ℕ} : ∀ ks : List RT,
    ks.Pairwise (fun a b => ∀ v, v ∈ a.verts → v ∈ b.verts → v ∈ X) →
    (∀ k ∈ ks, k.verts \ X ⊆ V) → (ks.map (fun k => (k.verts \ X).card)).sum ≤ V.card := by
  intro ks
  induction ks generalizing V with
  | nil => intros; simp
  | cons a ks ih =>
    intro hp hV
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.sum_cons]
    have h1 : (ks.map (fun k => (k.verts \ X).card)).sum ≤ (V \ (a.verts \ X)).card := by
      apply ih hp.2
      intro k hk v hv
      have hvk := Finset.mem_sdiff.1 hv
      refine Finset.mem_sdiff.2 ⟨hV k (List.mem_cons_of_mem _ hk) hv, fun hva => ?_⟩
      have hva' := Finset.mem_sdiff.1 hva
      exact hvk.2 (hp.1 k hk v hva'.1 hvk.1)
    have h2 : (a.verts \ X).card + (V \ (a.verts \ X)).card = V.card :=
      by have := Finset.card_sdiff_add_card_eq_card (hV a (by simp)); omega
    omega

theorem conn_kid_card {b Vk X : Finset ℕ} (hb : b ⊆ Vk) (hX : ∀ v ∈ X, v ∈ Vk → v ∈ b) :
    (b \ X).card + (Vk \ b).card ≤ (Vk \ X).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hb h1, h2⟩
    · exact ⟨h1, fun hx => h2 (hX u hx h1)⟩
  · rw [Finset.disjoint_left]
    intro u hu hu'
    exact (Finset.mem_sdiff.1 hu').2 (Finset.mem_sdiff.1 hu).1

theorem list_sum_add_const {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map (fun a => f a + c)).sum = (l.map f).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem niceOf_size_conn_key : ∀ (c : ℕ) (t : RT), t.Conn → t.verts.card ≤ c →
    (niceOf t).size + c + 1 ≤ c * t.size + t.rootBag.card + 2 * t.nleaves + 2 * (t.verts \ t.rootBag).card := by
  intro c t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hconn hc
    have hXc : X.card ≤ c := (Finset.card_le_card (by
      intro u hu; rw [RT.verts_node]; exact Or.inl hu)).trans hc
    rcases ks with _ | ⟨k, ks'⟩
    · rw [niceOf_size_nil]
      simp [RT.size_node, RT.nleaves_node_nil, RT.rootBag, RT.verts, RT.vertsL]
      omega
    · obtain ⟨hc1, hc2, hc3⟩ := (RT.conn_node_iff X _).1 hconn
      rw [RT.size_node, RT.nleaves_node_cons]
      set l := k :: ks' with hl
      -- per kid
      have hk : ∀ k' ∈ l, (conv X (niceOf k')).size + 1 + c ≤
          c * k'.size + X.card + 2 * (k'.verts \ X).card + 2 * k'.nleaves := by
        intro k' hk'
        have hv : k'.verts.card ≤ c := (Finset.card_le_card (RT.sub_verts hk')).trans hc
        have := ih k' hk' (hc1 k' hk') hv
        rw [conv_size_kid]
        have hcn := conn_kid_card (RT.rootBag_sub_verts k') (hc2 k' hk')
        have h1 := Finset.card_sdiff_add_card_inter k'.rootBag X
        have h2 := Finset.card_sdiff_add_card_inter X k'.rootBag
        rw [Finset.inter_comm X k'.rootBag] at h2
        omega
      have hsum := niceOf_size_cons X k ks'
      have hle := List.sum_le_sum hk
      rw [list_sum_add_const] at hle
      have hdis := sum_card_le (X := X) (V := (RT.node X l).verts \ X) l hc3 (by
        intro k' hk' u hu
        have := Finset.mem_sdiff.1 hu
        exact Finset.mem_sdiff.2 ⟨RT.sub_verts hk' this.1, this.2⟩)
      have hrhs : (l.map (fun k' => c * k'.size + X.card + 2 * (k'.verts \ X).card + 2 * k'.nleaves)).sum =
          c * (l.map RT.size).sum + l.length * X.card + 2 * (l.map (fun k' => (k'.verts \ X).card)).sum +
            2 * (l.map RT.nleaves).sum := by
        induction l with
        | nil => simp
        | cons a l ih2 => simp [ih2]; ring
      rw [hrhs] at hle
      have hn : l.length * X.card ≤ l.length * c := Nat.mul_le_mul_left _ hXc
      have hrb : (RT.node X l).rootBag = X := rfl
      rw [hrb]
      have hsm : ((l.map (fun k' => (conv X (niceOf k')).size + 1)).sum) = (niceOf (.node X l)).size + 1 := hsum.symm
      have : (l.map (fun k' => (conv X (niceOf k')).size + 1)).sum ≤ (l.map (fun k' => (conv X (niceOf k')).size + 1)).sum := le_rfl
      nlinarith

theorem niceOf_size_le {t : RT} (hc : t.Conn) : (niceOf t).size ≤ (t.verts.card + 2) * (t.size + 1) := by
  have := niceOf_size_conn_key t.verts.card t hc le_rfl
  have h1 : t.rootBag.card + 2 * (t.verts \ t.rootBag).card ≤ 2 * t.verts.card := by
    have := Finset.card_sdiff_add_card_inter t.verts t.rootBag
    have := Finset.card_le_card (RT.rootBag_sub_verts t)
    have h3 : (t.verts ∩ t.rootBag).card = t.rootBag.card := by
      rw [Finset.inter_eq_right.2 (RT.rootBag_sub_verts t)]
    omega
  have h2 := RT.nleaves_le_size t
  nlinarith

end Lax689794Proofs.Chars

end SourceModule57

-- Lax689794Proofs.Wrap.CompressSize
section SourceModule58

/-! ### `Lax689794Proofs.Wrap.CompressDefs` -/

section

namespace Lax689794Proofs.Trees

mutual
/-- *Compressed*: no kid's bag is contained in its parent's bag, recursively. -/
def Comp : RT → Prop
  | .node X ks => CompL X ks
def CompL (X : Finset ℕ) : List RT → Prop
  | [] => True
  | k :: ks => ¬ k.rootBag ⊆ X ∧ Comp k ∧ CompL X ks
end

namespace RT

theorem compressL_eq : ∀ ks : List RT, compressL ks = ks.map compress
  | [] => rfl
  | k :: ks => by simp [compressL, compressL_eq ks]

theorem compL_iff (X : Finset ℕ) : ∀ ks : List RT, CompL X ks ↔ ∀ k ∈ ks, ¬ k.rootBag ⊆ X ∧ Comp k
  | [] => by simp [CompL]
  | k :: ks => by
    simp only [CompL, List.mem_cons, forall_eq_or_imp]
    rw [compL_iff X ks, and_assoc]

theorem comp_node_iff (X : Finset ℕ) (ks : List RT) :
    Comp (.node X ks) ↔ ∀ k ∈ ks, ¬ k.rootBag ⊆ X ∧ Comp k := by
  rw [Comp, compL_iff]

theorem compress_node (X : Finset ℕ) (ks : List RT) :
    compress (.node X ks) = .node X (flatKids X (ks.map compress)) := by
  rw [compress, compressL_eq]

theorem rootBag_compress (t : RT) : (compress t).rootBag = t.rootBag := by
  cases t; simp [compress, rootBag]

/-- Membership in `flatKids`. -/
theorem mem_flatKids_iff (X : Finset ℕ) : ∀ (L : List RT) (e : RT), e ∈ flatKids X L ↔
    ∃ Y ls, RT.node Y ls ∈ L ∧ ((¬ Y ⊆ X ∧ e = .node Y ls) ∨ (Y ⊆ X ∧ e ∈ ls))
  | [], e => by simp [flatKids]
  | .node Y ls :: rest, e => by
    rw [flatKids]
    by_cases hY : Y ⊆ X
    · simp only [hY, if_true, List.mem_append, mem_flatKids_iff X rest e, List.mem_cons]
      constructor
      · rintro (h | ⟨Y', ls', h1, h2⟩)
        · exact ⟨Y, ls, Or.inl rfl, Or.inr ⟨hY, h⟩⟩
        · exact ⟨Y', ls', Or.inr h1, h2⟩
      · rintro ⟨Y', ls', h1 | h1, h2⟩
        · cases h1
          rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd hY h
          · exact Or.inl h
        · exact Or.inr ⟨Y', ls', h1, h2⟩
    · simp only [hY, if_false, List.mem_cons, mem_flatKids_iff X rest e]
      constructor
      · rintro (h | ⟨Y', ls', h1, h2⟩)
        · exact ⟨Y, ls, Or.inl rfl, Or.inl ⟨hY, h⟩⟩
        · exact ⟨Y', ls', Or.inr h1, h2⟩
      · rintro ⟨Y', ls', h1 | h1, h2⟩
        · cases h1
          rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact absurd h hY
        · exact Or.inr ⟨Y', ls', h1, h2⟩

/-- Every vertex of `X ∪ (kids)` survives `flatKids` (dissolved bags are inside `X`). -/
theorem mem_verts_flat (X : Finset ℕ) (L : List RT) (x : ℕ) :
    (x ∈ X ∨ ∃ e ∈ flatKids X L, x ∈ e.verts) ↔ (x ∈ X ∨ ∃ k ∈ L, x ∈ k.verts) := by
  simp only [mem_flatKids_iff]
  constructor
  · rintro (h | ⟨e, ⟨Y, ls, h1, h2⟩, hx⟩)
    · exact Or.inl h
    · rcases h2 with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact Or.inr ⟨_, h1, hx⟩
      · exact Or.inr ⟨_, h1, (verts_node Y ls).2 (Or.inr ⟨e, h, hx⟩)⟩
  · rintro (h | ⟨k, hk, hx⟩)
    · exact Or.inl h
    · obtain ⟨Y, ls⟩ := k
      by_cases hY : Y ⊆ X
      · rcases (verts_node Y ls).1 hx with h | ⟨e, he, hxe⟩
        · exact Or.inl (hY h)
        · exact Or.inr ⟨e, ⟨Y, ls, hk, Or.inr ⟨hY, he⟩⟩, hxe⟩
      · exact Or.inr ⟨_, ⟨Y, ls, hk, Or.inl ⟨hY, rfl⟩⟩, hx⟩

theorem mem_bagsL_flat (X : Finset ℕ) (L : List RT) (B : Finset ℕ) :
    B ∈ bagsL L → B ⊆ X ∨ B ∈ bagsL (flatKids X L) := by
  simp only [mem_bagsL_iff, mem_flatKids_iff]
  rintro ⟨k, hk, hB⟩
  obtain ⟨Y, ls⟩ := k
  by_cases hY : Y ⊆ X
  · rcases (bags_node Y ls).1 hB with rfl | ⟨e, he, hBe⟩
    · exact Or.inl hY
    · exact Or.inr ⟨e, ⟨Y, ls, hk, Or.inr ⟨hY, he⟩⟩, hBe⟩
  · exact Or.inr ⟨_, ⟨Y, ls, hk, Or.inl ⟨hY, rfl⟩⟩, hB⟩

end RT

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Wrap.CompressTD` -/

section

/-!
# `compress` preserves tree decompositions and widths, and produces a compressed, connected tree (P0)

* `verts_compress`, `bags_compress_sub`, `bags_compress_cover` : vertex set unchanged, bags only lose,
  every lost bag was inside a surviving one;
* `compress_conn_comp` : `t.Conn → (compress t).Conn ∧ Comp (compress t)`;
* `compress_isTD`, `compress_width`.
-/

namespace Lax689794Proofs.Trees

namespace RT

theorem verts_compress : ∀ t : RT, (compress t).verts = t.verts := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    ext x
    rw [compress_node, verts_node, verts_node, mem_verts_flat]
    simp only [List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro (h | ⟨k, hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, by rwa [← ih k hk]⟩
    · rintro (h | ⟨k, hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, by rwa [ih k hk]⟩

theorem bags_compress_cover : ∀ t : RT, ∀ B ∈ t.bags, ∃ B' ∈ (compress t).bags, B ⊆ B' := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro B hB
    rw [bags_node] at hB
    rcases hB with rfl | ⟨k, hk, hBk⟩
    · exact ⟨B, by rw [compress_node, bags_node]; exact Or.inl rfl, subset_rfl⟩
    · obtain ⟨B', hB', hBB'⟩ := ih k hk B hBk
      have h1 : B' ∈ bagsL (ks.map compress) :=
        (mem_bagsL_iff _ _).2 ⟨compress k, List.mem_map_of_mem hk, hB'⟩
      rcases mem_bagsL_flat X (ks.map compress) B' h1 with h | h
      · exact ⟨X, by rw [compress_node, bags_node]; exact Or.inl rfl, hBB'.trans h⟩
      · exact ⟨B', by rw [compress_node, bags_node]; exact Or.inr ((mem_bagsL_iff _ _).1 h), hBB'⟩

/-! ### connectedness and compressedness -/

/-- The `X`-level clauses of `Conn`, for a list of kids. -/
def Lvl (X : Finset ℕ) (L : List RT) : Prop :=
  (∀ k ∈ L, ∀ v ∈ X, v ∈ verts k → v ∈ rootBag k) ∧
    L.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ X)

theorem flat_verts_sub (X : Finset ℕ) (L : List RT) :
    ∀ e ∈ flatKids X L, ∃ c ∈ L, e.verts ⊆ c.verts := by
  intro e he
  obtain ⟨Y, ls, h1, h2⟩ := (mem_flatKids_iff X L e).1 he
  refine ⟨_, h1, ?_⟩
  rcases h2 with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact subset_rfl
  · exact sub_verts h

theorem flat_pairwise (X : Finset ℕ) : ∀ L : List RT, (∀ c ∈ L, Conn c) →
    L.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ X) →
    (flatKids X L).Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ X)
  | [], _, _ => by simp [flatKids]
  | .node Y ls :: rest, hconn, hp => by
    rw [List.pairwise_cons] at hp
    have hconn' : ∀ c ∈ rest, Conn c := fun c hc => hconn c (List.mem_cons_of_mem _ hc)
    have ih := flat_pairwise X rest hconn' hp.2
    have hc := (conn_node_iff Y ls).1 (hconn _ (List.mem_cons_self))
    have cross : ∀ (a : RT), (∃ c ∈ (RT.node Y ls :: rest), a.verts ⊆ c.verts) → ∀ b ∈ flatKids X rest,
        (RT.node Y ls).verts ⊆ (RT.node Y ls).verts → a.verts ⊆ (RT.node Y ls).verts →
        ∀ v, v ∈ verts a → v ∈ verts b → v ∈ X := by
      intro a _ b hb _ hav v hva hvb
      obtain ⟨c', hc', hbc⟩ := flat_verts_sub X rest b hb
      exact hp.1 c' hc' v (hav hva) (hbc hvb)
    rw [flatKids]
    by_cases hY : Y ⊆ X
    · rw [if_pos hY, List.pairwise_append]
      refine ⟨hc.2.2.imp (fun h v h1 h2 => hY (h v h1 h2)), ih, ?_⟩
      intro a ha b hb
      exact cross a ⟨_, List.mem_cons_self, sub_verts ha⟩ b hb subset_rfl (sub_verts ha)
    · rw [if_neg hY, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro b hb
      exact cross _ ⟨_, List.mem_cons_self, subset_rfl⟩ b hb subset_rfl subset_rfl

theorem flat_conn_comp (X : Finset ℕ) (L : List RT) (hL : ∀ c ∈ L, Conn c ∧ Comp c) (hlv : Lvl X L) :
    Conn (.node X (flatKids X L)) ∧ Comp (.node X (flatKids X L)) := by
  obtain ⟨hC2, hC3⟩ := hlv
  have hE : ∀ e ∈ flatKids X L, Conn e ∧ Comp e ∧ ¬ e.rootBag ⊆ X ∧
      (∀ v ∈ X, v ∈ verts e → v ∈ rootBag e) := by
    intro e he
    obtain ⟨Y, ls, h1, h2⟩ := (mem_flatKids_iff X L e).1 he
    obtain ⟨hc, hcomp⟩ := hL _ h1
    have hc' := (conn_node_iff Y ls).1 hc
    have hcomp' := (comp_node_iff Y ls).1 hcomp
    rcases h2 with ⟨hY, rfl⟩ | ⟨hY, h⟩
    · exact ⟨hc, hcomp, hY, hC2 _ h1⟩
    · obtain ⟨hck, hcomp2⟩ := hcomp' e h
      have hev : e.verts ⊆ (RT.node Y ls).verts := sub_verts h
      have hin : ∀ v ∈ X, v ∈ e.verts → v ∈ Y := fun v hv hve => hC2 _ h1 v hv (hev hve)
      refine ⟨hc'.1 e h, hcomp2, fun hs => hck fun v hv => hin v (hs hv) (rootBag_sub_verts e hv),
        fun v hv hve => hc'.2.1 e h v (hin v hv hve) hve⟩
  rw [conn_node_iff, comp_node_iff]
  refine ⟨⟨fun e he => (hE e he).1, fun e he => (hE e he).2.2.2,
    flat_pairwise X L (fun c hc => (hL c hc).1) hC3⟩, fun e he => ⟨(hE e he).2.2.1, (hE e he).2.1⟩⟩

theorem compress_conn_comp : ∀ t : RT, Conn t → Conn (compress t) ∧ Comp (compress t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := (conn_node_iff X ks).1 h
    rw [compress_node]
    apply flat_conn_comp
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      exact ih k hk (h1 k hk)
    · refine ⟨?_, ?_⟩
      · intro c hc v hv hvc
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
        rw [verts_compress] at hvc
        rw [rootBag_compress]
        exact h2 k hk v hv hvc
      · rw [List.pairwise_map]
        exact h3.imp (fun h v hv1 hv2 => h v (by rwa [verts_compress] at hv1) (by rwa [verts_compress] at hv2))

end RT

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Wrap.CompressSize` -/

section

/-!
# `compress`: the decomposition facts and the size bound (P0)

* `compress_isTD`, `compress_width` ;
* `size_le_of_comp` : a connected, compressed tree has at most `1 + |V \ root bag|` nodes (every non-root node owns
  the vertices of its bag that are not in its parent's bag; connectedness makes these sets disjoint);
* `compress_size_le` : `(compress t).size ≤ |V(t)| + 1` for a connected `t`.
-/

namespace Lax689794Proofs.Trees

open Lax689794Proofs.Chars

theorem compress_isTD {G : SimpleGraph ℕ} {U : Finset ℕ} {t : RT} (h : t.IsTD G U) : (compress t).IsTD G U := by
  refine ⟨by rw [RT.verts_compress]; exact h.verts_eq, ?_, (RT.compress_conn_comp t h.conn).1⟩
  intro u v huv hu hv
  obtain ⟨X, hX, hxu, hxv⟩ := h.edges u v huv hu hv
  obtain ⟨X', hX', hXX'⟩ := RT.bags_compress_cover t X hX
  exact ⟨X', hX', hXX' hxu, hXX' hxv⟩

end Lax689794Proofs.Trees

end

end SourceModule58

-- Lax689794Proofs.Wrap.ImproveC
section SourceModule59

/-! ### `Lax689794Proofs.Wrap.Improve` -/

/-! ### `Lax689794Proofs.Wrap.ImproveC` -/

section

/-!
# `improveC`, `decomposeC`: the polynomial-size wrapper (work package P0)

`improveC` is `improve` with a `compress` between `extract` and `niceOf`.  The machine layer runs
`improveC` / `decomposeC` (not `improve` / `decompose`): the latter feed an arbitrary extracted tree to the
next round, so the nice trees grow by a factor ≈ 2.2 per round.

* `improveC_correct`       : as `improve_correct`, plus the size bound `(|U| + 2)²` of the result;
* `decomposeC_correct_final`, `decomposeC_words_final` : as for `decompose` (same conclusions);
* `decomposeC_size_le`     : after round `i` the nice tree has at most `(i + 2)²` nodes.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

/-- Correctness and the size bound of `decomposeC`, on `range i ⊆ W`. -/
theorem decomposeC_correct_final (adj : Adj) (W : Finset ℕ) (hs : adj.SymmOn W) (k : ℕ) :
    ∀ i, Finset.range i ⊆ W →
    (decomposeC adj k i = none ↔ ¬ HasTW adj (Finset.range i) k) ∧
    (∀ t, decomposeC adj k i = some t → t.IsNiceTD adj.graph (Finset.range i) k ∧
      t.size ≤ (i + 2) * (i + 2)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [decomposeC, hasTW_empty], ?_⟩
    intro t ht
    simp only [decomposeC, Option.some.injEq] at ht
    subst ht
    refine ⟨⟨trivial, ⟨rfl, fun u v _ hu _ => absurd hu (by simp), by simp [NT.toRT, RT.Conn, RT.ConnL]⟩,
      by intro X hX; simp [NT.toRT, RT.bags, RT.bagsL] at hX; simp [hX]⟩, by simp [NT.size]⟩
  | succ i ih =>
    intro hW
    have hWi : Finset.range i ⊆ W := (Finset.range_subset_range.2 (Nat.le_succ i)).trans hW
    obtain ⟨ih1, ih2⟩ := ih hWi
    cases hd : decomposeC adj k i with
    | none =>
      have hn : ¬ HasTW adj (Finset.range i) k := ih1.1 hd
      refine ⟨by simp [decomposeC, hd]; exact fun h => hn (hasTW_mono (Finset.range_subset_range.2 (Nat.le_succ i)) h),
        by simp [decomposeC, hd]⟩
    | some t =>
      have ht := (ih2 t hd).1
      have hadd := addEverywhere_isNiceTD (v := i) ht (by simp)
      rw [← Finset.range_add_one] at hadd
      obtain ⟨j1, j2⟩ := improveC_correct hs hW hadd k
      simp only [decomposeC, hd, Option.bind_some]
      refine ⟨j1, fun t' ht' => ?_⟩
      obtain ⟨a, b⟩ := j2 t' ht'
      refine ⟨a, ?_⟩
      simpa using b

end Lax689794Proofs.Chars

end

end SourceModule59

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

theorem encCTL_eq : ∀ ks : List CT, encCTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encCTL, toVal_cons]; rw [encCTL_eq ks]; rfl

@[simp] theorem toVal_ct (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    toVal (CT.node S y ks) = Val.cons (toVal S) (Val.cons (toVal y) (toVal ks)) := by
  show encCT _ = _
  simp only [encCT, encCTL_eq]

/-! ## `RT` -/

theorem encRTL_eq : ∀ ks : List RT, encRTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encRTL, toVal_cons]; rw [encRTL_eq ks]; rfl

@[simp] theorem toVal_rt (X : Finset ℕ) (ks : List RT) :
    toVal (RT.node X ks) = Val.cons (toVal X) (toVal ks) := by
  show encRT _ = _
  simp only [encRT, encRTL_eq]

/-! ## `NT` -/

@[simp] theorem toVal_nt_leaf : toVal NT.leaf = Val.nat 0 := by rfl

@[simp] theorem toVal_nt_intro (v : ℕ) (c : NT) :
    toVal (NT.intro v c) = Val.cons (.nat 1) (.cons (.nat v) (toVal c)) := by rfl

@[simp] theorem toVal_nt_forget (v : ℕ) (c : NT) :
    toVal (NT.forget v c) = Val.cons (.nat 2) (.cons (.nat v) (toVal c)) := by rfl

@[simp] theorem toVal_nt_join (a b : NT) :
    toVal (NT.join a b) = Val.cons (.nat 3) (.cons (toVal a) (toVal b)) := by rfl

/-! ## `CNode`, `AR` -/

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Size.RealC
section SourceModule62

/-! ### `Lax689794Proofs.Size.RealA` -/

section

/-!
# Size bounds (P1), part 7: sizes of real trees (1): the measure `AR.nsz`

`AR.nsz` counts the nodes of `AR.toRT`: `chsz` of the chains (a chain node plus the size of its junk subtrees; an empty chain
still yields one node) plus the `w` of the kids.

* `toRT_size`      : `(AR.toRT r).size = r.nsz`;
* `analyze_w_le`   : `(analyze B t).w ≤ t.size` (so `(analyze B t).toRT.size ≤ t.size`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem sizeL_eq' : ∀ ks : List RT, RT.sizeL ks = (ks.map RT.size).sum
  | [] => rfl
  | k :: ks => by simp [RT.sizeL, sizeL_eq' ks]

theorem size_node' (X : Finset ℕ) (ks : List RT) : (RT.node X ks).size = 1 + (ks.map RT.size).sum := by
  simp [RT.size, sizeL_eq']

/-- Size of the junk of a chain node. -/
def CNode.jsz (n : CNode) : ℕ := (n.junk.map RT.size).sum

/-- Nodes contributed by a chain: one per chain node (at least one), plus the junk. -/
def chsz (ns : List CNode) : ℕ := max 1 ns.length + (ns.map CNode.jsz).sum

mutual
/-- The number of nodes of `toRT`. -/
def AR.nsz : AR → ℕ
  | .run _ c ks => chsz c + AR.nszL ks
def AR.nszL : List AR → ℕ
  | [] => 0
  | k :: ks => AR.nsz k + AR.nszL ks
end

theorem AR.nszL_eq : ∀ ks : List AR, AR.nszL ks = (ks.map AR.nsz).sum
  | [] => rfl
  | k :: ks => by simp [AR.nszL, AR.nszL_eq ks]

theorem chainToRT_size : ∀ (c : List CNode) (ks : List RT),
    (AR.chainToRT c ks).size = chsz c + (ks.map RT.size).sum
  | [], ks => by simp [AR.chainToRT, size_node', chsz]
  | [n], ks => by
    simp [AR.chainToRT, size_node', chsz, CNode.jsz, List.sum_append]
    omega
  | n :: m :: r, ks => by
    have ih := chainToRT_size (m :: r) ks
    simp only [AR.chainToRT, size_node', List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih] 
    simp only [chsz, List.length_cons, List.map_cons, List.sum_cons, CNode.jsz]
    omega

mutual
theorem toRT_size_rec : ∀ r : AR, r.toRT.size = r.nsz
  | .run S c ks => by
    rw [AR.toRT_run, chainToRT_size, AR.nsz, ← AR.toRTL_eq, toRTL_size_rec ks]
theorem toRTL_size_rec : ∀ ks : List AR, ((AR.toRTL ks).map RT.size).sum = AR.nszL ks
  | [] => rfl
  | k :: ks => by
    simp only [AR.toRTL, List.map_cons, List.sum_cons, AR.nszL, toRT_size_rec k, toRTL_size_rec ks]
end

theorem toRT_size_pair : (type_of% @toRT_size_rec) ∧ (type_of% @toRTL_size_rec) :=
  ⟨@toRT_size_rec, @toRTL_size_rec⟩

theorem toRT_size : type_of% @toRT_size_rec := toRT_size_pair.1

theorem sum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.filter_cons, h, ih.symm]; omega
    · simp only [Bool.not_eq_true] at h
      simp [List.filter_cons, h, ih.symm]; omega

theorem sortAR_nsz (S : Finset ℕ) (l : List AR) : ((sortAR S l).map AR.nsz).sum = (l.map AR.nsz).sum := by
  unfold sortAR
  exact ((List.mergeSort_perm _ _).map _).sum_eq

theorem analyzeNode_gen (S : Finset ℕ) (X : Finset ℕ) (kids : List (RT × AR)) (pr : RT × AR → Bool)
    (hk : ∀ p ∈ kids, p.2.nsz ≤ p.1.size) :
    (match (kids.filter (fun p => !pr p)).map Prod.snd with
      | [] => AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] []
      | [k] => if k.S = S then AR.run S (⟨X, (kids.filter pr).map Prod.fst⟩ :: k.chain) k.kids
               else AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] [k]
      | ks => AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] (sortAR S ks)).nsz ≤
      1 + (kids.map (fun p => p.1.size)).sum := by
  have hsplit := sum_filter_split kids pr (fun p => p.1.size)
  have hQ : (((kids.filter (fun p => !pr p)).map Prod.snd).map AR.nsz).sum ≤
      ((kids.filter (fun p => !pr p)).map (fun p => p.1.size)).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro p hp
    exact hk p (List.mem_of_mem_filter hp)
  have hJ : ((((kids.filter pr).map Prod.fst).map RT.size).sum) =
      ((kids.filter pr).map (fun p => p.1.size)).sum := by
    rw [List.map_map]; rfl
  split
  · rename_i hc
    rw [hc] at hQ
    simp only [AR.nsz, chsz, CNode.jsz, AR.nszL, List.length_singleton, List.map_singleton, List.sum_singleton,
      List.sum_nil, List.map_nil] at *
    omega
  · rename_i k hc
    rw [hc] at hQ
    simp only [List.map_singleton, List.sum_singleton] at hQ
    rcases k with ⟨S', c, ks'⟩
    simp only [AR.S, AR.chain, AR.kids]
    by_cases hS : S' = S
    · simp only [hS, ↓reduceIte]
      simp only [AR.nsz, chsz, CNode.jsz, List.length_cons, List.map_cons, List.sum_cons] at *
      omega
    · simp only [hS, ↓reduceIte]
      simp only [AR.nsz, chsz, CNode.jsz, AR.nszL, List.length_singleton, List.map_singleton,
        List.sum_singleton, add_zero] at *
      omega
  · rename_i hne hne1
    simp only [AR.nsz, chsz, CNode.jsz, List.length_singleton, List.map_singleton, List.sum_singleton,
      AR.nszL_eq, sortAR_nsz] at *
    omega

theorem analyze_nsz_le (B : Finset ℕ) : ∀ t : RT, (analyze B t).nsz ≤ t.size := by
  intro t
  induction t using RT.ind with
  | h X ks ih =>
    rw [analyze_node, size_node']
    have hk : ∀ p ∈ ks.map (fun k => (k, analyze B k)), p.2.nsz ≤ p.1.size := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact ih k hk
    have hks : (ks.map RT.size).sum = ((ks.map (fun k => (k, analyze B k))).map (fun p => p.1.size)).sum := by
      rw [List.map_map]; rfl
    rw [hks]
    exact analyzeNode_gen (X ∩ B) X _ (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)) hk

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealB` -/

section

/-!
# Size bounds (P1), part 8: sizes of real trees (2): `applyPlan`

`planCost` bounds the growth of `AR.nsz` (= size of the reassembled tree) under `applyRun`:
a first-type cut duplicates one chain node (`dupAfter`), a region plan adds one node per `endAt`, a new branch adds its
`branchRT` (`chain.length + 1` nodes).  For a plan of `introPlans v N T` the number of `endAt`'s is at most the number of
leaf runs of `T` (`wcost_le_leaves`: the `endAt`'s of a plan form an antichain of runs).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## chains -/

theorem chsz_dupAfter_le (i : ℕ) (ns : List CNode) : chsz (dupAfter i ns) ≤ chsz ns + 1 := by
  unfold dupAfter
  split
  · omega
  · rename_i n hn
    have h1 : (ns.take (i + 1) ++ [(⟨n.bag, []⟩ : CNode)] ++ ns.drop (i + 1)).length = ns.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      have : i + 1 ≤ ns.length := by
        have := (List.getElem?_eq_some_iff.1 hn).1; omega
      omega
    have h2 : ((ns.take (i + 1) ++ [(⟨n.bag, []⟩ : CNode)] ++ ns.drop (i + 1)).map CNode.jsz).sum =
        (ns.map CNode.jsz).sum := by
      have := congrArg (fun l => (l.map CNode.jsz).sum) (List.take_append_drop (i + 1) ns)
      simp only [List.map_append, List.sum_append] at this ⊢
      simp [CNode.jsz]
    unfold chsz
    rw [h1, h2]
    omega

theorem sum_jsz_mapIdx_le (g : ℕ → ℕ) : ∀ (ns : List CNode) (f : ℕ → CNode → CNode),
    (∀ i n, (f i n).jsz ≤ n.jsz + g i) →
    ((ns.mapIdx f).map CNode.jsz).sum ≤ (ns.map CNode.jsz).sum + ∑ i ∈ Finset.range ns.length, g i
  | [], f, _ => by simp
  | n :: r, f, h => by
    have ih := sum_jsz_mapIdx_le (fun i => g (i + 1)) r (fun i => f (i + 1)) (fun i m => h (i + 1) m)
    have h0 := h 0 n
    simp only [List.mapIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    omega

theorem chsz_addV_le (v s : ℕ) (e : Option ℕ) (ns : List CNode) : chsz (addV v s e ns) ≤ chsz ns := by
  unfold addV chsz
  rw [List.length_mapIdx]
  refine Nat.add_le_add_left ((sum_jsz_mapIdx_le (fun _ => 0) ns _ ?_).trans (by simp)) _
  intro i n
  split_ifs <;> simp [CNode.jsz]

theorem chsz_addJunk_le (x : ℕ) (br : RT) (ns : List CNode) : chsz (addJunk x br ns) ≤ chsz ns + br.size := by
  unfold addJunk chsz
  rw [List.length_mapIdx]
  have := sum_jsz_mapIdx_le (fun i => if i = x then br.size else 0) ns
    (fun i n => if i = x then ⟨n.bag, n.junk ++ [br]⟩ else n)
    (by
      intro i n
      split_ifs <;> simp [CNode.jsz, List.sum_append])
  have h2 : ∑ i ∈ Finset.range ns.length, (if i = x then br.size else 0) ≤ br.size := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  omega

theorem chsz_cutAt_le (y w : List ℕ) (c : Cut) (ns : List CNode) : chsz (cutAt y w c ns).1 ≤ chsz ns + 1 := by
  cases c with
  | t1 f => exact chsz_dupAfter_le _ _
  | t2 f => simp [cutAt]

/-! ## region plans -/

mutual
/-- The number of `endAt`'s of a region plan. -/
def wcost : WPlan → ℕ
  | .endAt _ => 1
  | .whole ps => wcostL ps
def wcostL : List (Option WPlan) → ℕ
  | [] => 0
  | p :: ps => wcostO p + wcostL ps
def wcostO : Option WPlan → ℕ
  | none => 0
  | some p => wcost p
end

mutual
theorem processRun_nsz_le_rec (v : ℕ) (pre : Option Cut) : ∀ (wp : WPlan) (r : AR),
    (processRun v pre wp r).nsz ≤ r.nsz + (if pre.isSome then 1 else 0) + wcost wp
  | wp, .run S ns ks => by
    cases wp with
    | endAt c =>
      simp only [processRun, AR.nsz, wcost]
      rcases pre with _ | c'
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        have h1 := chsz_addV_le v 0 (some (cutAt (typical (ns.map fun n : CNode => n.bag.card))
          (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).2) (cutAt (typical (ns.map fun n : CNode => n.bag.card))
          (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).1
        have h2 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns
        omega
      · simp only [Option.isSome_some, if_true]
        refine le_trans (Nat.add_le_add_right (chsz_addV_le _ _ _ _) _) ?_
        have h1 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c' 
          (cutAt (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).1
        have h2 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns
        omega
    | whole ps =>
      simp only [processRun, AR.nsz, wcost]
      have h3 := applyKids_nszL_le_rec v ps ks
      rcases pre with _ | c'
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        have h1 := chsz_addV_le v 0 none ns
        omega
      · simp only [Option.isSome_some, if_true]
        refine le_trans (Nat.add_le_add_right (chsz_addV_le _ _ _ _) _) ?_
        have h1 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c' ns
        omega
theorem applyKids_nszL_le_rec (v : ℕ) : ∀ (ps : List (Option WPlan)) (ks : List AR),
    AR.nszL (applyKids v ps ks) ≤ AR.nszL ks + wcostL ps
  | [], ks => by simp [applyKids, wcostL]
  | _ :: _, [] => by simp [applyKids, AR.nszL]
  | p :: ps, k :: ks => by
    have h1 := applyOpt_nsz_le_rec v p k
    have h2 := applyKids_nszL_le_rec v ps ks
    simp only [applyKids, AR.nszL, wcostL]
    omega
theorem applyOpt_nsz_le_rec (v : ℕ) : ∀ (p : Option WPlan) (k : AR), (applyOpt v p k).nsz ≤ k.nsz + wcostO p
  | none, k => by simp [applyOpt, wcostO]
  | some p, k => by
    have := processRun_nsz_le_rec v none p k
    simpa [applyOpt, wcostO] using this
end

theorem processRun_nsz_le_pair : (type_of% @processRun_nsz_le_rec) ∧ (type_of% @applyKids_nszL_le_rec) ∧ (type_of% @applyOpt_nsz_le_rec) :=
  ⟨@processRun_nsz_le_rec, @applyKids_nszL_le_rec, @applyOpt_nsz_le_rec⟩

theorem processRun_nsz_le : type_of% @processRun_nsz_le_rec := processRun_nsz_le_pair.1

/-! ## plans -/

/-- The growth of the reassembled tree under a plan. -/
def planCost : Plan → ℕ
  | .att c chain _ => (if c.isSome then 1 else 0) + chain.length + 1
  | .top pre w => (if pre.isSome then 1 else 0) + wcost w

theorem branchRT_size (v : ℕ) (chain : List (Finset ℕ)) (M : Finset ℕ) :
    (branchRT v chain M).size = chain.length + 1 := by
  induction chain with
  | nil => simp [branchRT, size_node']
  | cons X chain ih =>
    have : branchRT v (X :: chain) M = RT.node X [branchRT v chain M] := by simp [branchRT]
    rw [this, size_node']
    simp [ih]
    omega

theorem applyAt_nsz_le (v : ℕ) : ∀ (p : Plan) (r : AR), (applyAt v p r).nsz ≤ r.nsz + planCost p
  | .att c chain M, .run S ns ks => by
    simp only [applyAt, AR.nsz, planCost]
    refine le_trans (Nat.add_le_add_right (chsz_addJunk_le _ _ _) _) ?_
    rw [branchRT_size]
    rcases c with _ | ct
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      omega
    · simp only [Option.isSome_some, if_true]
      have := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card))
        (witnesses (ns.map fun n : CNode => n.bag.card)) ct ns
      omega
  | .top pre w, r => by
    simpa [applyAt, planCost, add_assoc] using processRun_nsz_le v pre w r

theorem modifyNth_nszL_le {f : AR → AR} {d : ℕ} (hf : ∀ r, (f r).nsz ≤ r.nsz + d) :
    ∀ (i : ℕ) (ks : List AR), AR.nszL (modifyNth f i ks) ≤ AR.nszL ks + d
  | _, [] => by simp [modifyNth, AR.nszL]
  | 0, k :: ks => by
    have := hf k
    simp only [modifyNth, AR.nszL]; omega
  | i + 1, k :: ks => by
    have := modifyNth_nszL_le hf i ks
    simp only [modifyNth, AR.nszL]; omega

theorem applyRun_nsz_le (v : ℕ) (p : Plan) : ∀ (path : List ℕ) (r : AR),
    (applyRun v p path r).nsz ≤ r.nsz + planCost p
  | [], r => by simpa [applyRun] using applyAt_nsz_le v p r
  | i :: rest, .run S ns ks => by
    have := modifyNth_nszL_le (f := applyRun v p rest) (d := planCost p)
      (fun r => applyRun_nsz_le v p rest r) i ks
    simp only [applyRun, AR.nsz]
    omega

/-- **`applyPlan` grows the tree by at most `planCost`.** -/
theorem applyPlan_size_le (v : ℕ) (N B : Finset ℕ) (path : List ℕ) (p : Plan) (t : RT) :
    (applyPlan v N B path p t).size ≤ t.size + planCost p := by
  unfold applyPlan
  rw [toRT_size]
  have h1 := applyRun_nsz_le v p path (analyze B t)
  have h2 := analyze_nsz_le B t
  omega

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealC` -/

section

/-!
# Size bounds (P1), part 9: the cost of the plans of `introPlans`

For a run tree `T` all of whose labels have at most `b` vertices, every plan `pl` of `introPlans v N T` satisfies
`planCost pl ≤ leaves T + b + 3` (`planCost_le_of_mem_introPlans`): a region plan has at most `leaves T` `endAt`'s
(`wcost_le_leaves`) and a new branch has a chain of at most `|S| + 1` sets (`allChains_chain_length_le`).
`leaves` and the labels are invariant under `DomC` (`DomC.leaves_eq`, `DomC.LB`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-! ## labels -/

mutual
/-- Every label has at most `b` vertices. -/
def LB (b : ℕ) : CT → Prop
  | node S _ ks => S.card ≤ b ∧ LBL b ks
def LBL (b : ℕ) : List CT → Prop
  | [] => True
  | k :: ks => LB b k ∧ LBL b ks
end

theorem LBL_iff {b : ℕ} : ∀ {ks : List CT}, LBL b ks ↔ ∀ k ∈ ks, LB b k
  | [] => by simp [LBL]
  | k :: ks => by simp [LBL, LBL_iff (ks := ks)]

theorem LB.kids {b : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : LB b (node S y ks)) :
    ∀ k ∈ ks, LB b k := LBL_iff.1 h.2

theorem LB.of_good {B : Finset ℕ} : ∀ {t : CT}, Good B t → LB B.card t := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg
    exact ⟨Finset.card_le_card hg.label_sub, LBL_iff.2 fun k hk => ih k hk (hg.kids k hk)⟩

/-! ## `DomC` preserves shape -/

mutual
theorem DomC.leaves_eq_rec : ∀ {a b : CT}, DomC a b → leaves a = leaves b
  | node S y ks, node S' y' ks', h => by
    have hl := DomCL.length_eq h.2.2
    have hs := DomCL.leavesL_eq_rec h.2.2
    simp only [leaves]
    have : ks.isEmpty = ks'.isEmpty := by
      cases ks <;> cases ks' <;> simp_all
    rw [this, hs]
theorem DomCL.leavesL_eq_rec : ∀ {a b : List CT}, DomCL a b → leavesL a = leavesL b
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by simp only [leavesL, DomC.leaves_eq_rec h.1, DomCL.leavesL_eq_rec h.2]
end

theorem DomC.leaves_eq_pair : (type_of% @DomC.leaves_eq_rec) ∧ (type_of% @DomCL.leavesL_eq_rec) :=
  ⟨@DomC.leaves_eq_rec, @DomCL.leavesL_eq_rec⟩

theorem DomC.leaves_eq : type_of% @DomC.leaves_eq_rec := DomC.leaves_eq_pair.1

mutual
theorem DomC.LB_iff_rec : ∀ {a c : CT} {b : ℕ}, DomC a c → (LB b a ↔ LB b c)
  | node S y ks, node S' y' ks', b, h => by
    simp only [LB]
    rw [h.1, DomCL.LBL_iff_rec h.2.2]
theorem DomCL.LBL_iff_rec : ∀ {a c : List CT} {b : ℕ}, DomCL a c → (LBL b a ↔ LBL b c)
  | [], [], _, _ => Iff.rfl
  | k :: ks, k' :: ks', b, h => by
    simp only [LBL]
    rw [DomC.LB_iff_rec h.1, DomCL.LBL_iff_rec h.2]
end

theorem DomC.LB_iff_pair : (type_of% @DomC.LB_iff_rec) ∧ (type_of% @DomCL.LBL_iff_rec) :=
  ⟨@DomC.LB_iff_rec, @DomCL.LBL_iff_rec⟩

theorem DomC.LB_iff : type_of% @DomC.LB_iff_rec := DomC.LB_iff_pair.1

/-! ## leaves -/

theorem leaves_le_of_mem {S : Finset ℕ} {y : List ℕ} {ks : List CT} {k : CT} (hk : k ∈ ks) :
    leaves k ≤ leaves (node S y ks) := by
  have hne : ks ≠ [] := List.ne_nil_of_mem hk
  rw [leaves_node_ne_nil _ _ _ hne]
  have : ∀ ks' : List CT, k ∈ ks' → leaves k ≤ leavesL ks' := by
    intro ks'
    induction ks' with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [leavesL]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega
  exact this ks hk

theorem leavesL_le_leaves (S : Finset ℕ) (y : List ℕ) (ks : List CT) : leavesL ks ≤ leaves (node S y ks) := by
  by_cases h : ks = []
  · subst h; simp [leavesL]
  · rw [leaves_node_ne_nil _ _ _ h]

/-- **A well-formed characteristic has at most `|B| + 1` leaf runs.** -/
theorem Wf.leaves_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) : leaves t ≤ B.card + 1 := by
  by_cases hk : t.kids = []
  · have : leaves t = 1 := by
      cases t with
      | node S y ks => simp only [kids] at hk; subst hk; exact leaves_node_nil _ _
    omega
  · have := leaves_le_of_kids_ne_nil (B := B) t h.good h.conn hk
    have h2 : (t.verts \ t.S).card ≤ B.card := by
      rw [← h.verts_eq]; exact Finset.card_le_card Finset.sdiff_subset
    omega

/-! ## `wcost ≤ leaves` -/

mutual
theorem wcost_le_leaves_rec (v : ℕ) : ∀ (lo : ℕ) (t : CT), ∀ x ∈ winPlans v lo t, wcost x.1 ≤ leaves t
  | lo, node S y ks, x, hx => by
    simp only [winPlans, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨combo, hcombo, rfl⟩
    · simp only [wcost]; exact leaves_pos _
    · simp only [wcost]; exact leaves_pos _
    · simp only [wcost]
      exact le_trans (kidChoices_wcost_le_rec v ks combo hcombo) (leavesL_le_leaves S y ks)
theorem kidChoices_wcost_le_rec (v : ℕ) : ∀ (ks : List CT), ∀ combo ∈ kidChoices v ks,
    wcostL (combo.map (·.1)) ≤ leavesL ks
  | [], combo, h => by
    simp only [kidChoices, List.mem_singleton] at h; subst h; simp [wcostL, leavesL]
  | k :: ks, combo, h => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    have h1 := kidChoices_wcost_le_rec v ks combo' hcombo'
    have h2 : wcostO o.1 ≤ leaves k := by
      rcases List.mem_cons.1 ho with rfl | ho
      · simp [wcostO]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        simpa [wcostO] using wcost_le_leaves_rec v 0 k p hp
    simp only [List.map_cons, wcostL, leavesL]
    omega
end

theorem wcost_le_leaves_pair : (type_of% @wcost_le_leaves_rec) ∧ (type_of% @kidChoices_wcost_le_rec) :=
  ⟨@wcost_le_leaves_rec, @kidChoices_wcost_le_rec⟩

theorem wcost_le_leaves : type_of% @wcost_le_leaves_rec := wcost_le_leaves_pair.1

theorem chainsGo_chain_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ)
    (chain : List (Finset ℕ)), ∀ x ∈ chainsGo cands fuel bound chain, x.1.length ≤ chain.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map] at hx
    obtain ⟨M, _, rfl⟩ := hx
    simp
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨M, _, rfl⟩ | ⟨X, _, hx⟩
    · simp
    · have := ih X (chain ++ [X]) x hx
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem allChains_chain_length_le (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.1.length ≤ S.card + 1 := by
  intro x hx
  unfold allChains at hx
  have := chainsGo_chain_length_le _ _ _ _ x hx
  simpa using this

theorem planCost_wtop_le (v : ℕ) (t : CT) : ∀ x ∈ wtopPlans v t, planCost x.1 ≤ leaves t + 1 := by
  intro x hx
  cases t with
  | node S y ks =>
    simp only [wtopPlans, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with (⟨p, hp, rfl⟩ | ⟨f, _, p, hp, rfl⟩) | ⟨f, _, p, hp, rfl⟩
    · have := wcost_le_leaves v 0 _ p hp
      simp only [planCost]; simp; omega
    · have := wcost_le_leaves v f _ p hp
      simp only [planCost]; simp; omega
    · have := wcost_le_leaves v (f + 1) _ p hp
      simp only [planCost]; simp; omega

theorem planCost_att_le (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    ∀ x ∈ attachPlans v N (node S y ks), planCost x.1 ≤ S.card + 3 := by
  intro x hx
  simp only [attachPlans, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map] at hx
  obtain ⟨⟨chain, M⟩, hcm, hx⟩ := hx
  have hc := allChains_chain_length_le S N _ hcm
  simp only at hc
  rcases hx with (rfl | ⟨f, _, rfl⟩) | ⟨f, _, rfl⟩ <;> simp only [planCost] <;> simp <;> omega

theorem introKids_planCost_le (v : ℕ) (N S : Finset ℕ) (y : List ℕ) (U : ℕ) :
    ∀ (ks pre : List CT), (∀ k ∈ ks, ∀ x ∈ introPlans v N k, planCost x.2.1 ≤ U) →
      ∀ x ∈ introKids v N S y pre ks, planCost x.2.1 ≤ U
  | [], _, _, x, hx => by simp [introKids] at hx
  | k :: post, pre, h, x, hx => by
    simp only [introKids, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · exact h k (by simp) r hr
    · exact introKids_planCost_le v N S y U post (pre ++ [k]) (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) x hx

/-- **The plans of `introPlans` are cheap.** -/
theorem planCost_le_of_mem_introPlans (v : ℕ) (N : Finset ℕ) {b : ℕ} :
    ∀ (T : CT), LB b T → ∀ x ∈ introPlans v N T, planCost x.2.1 ≤ leaves T + b + 3 := by
  intro T
  induction T using CT.ind with
  | h S y ks ih =>
    intro hl x hx
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with (⟨p, ⟨hp, -⟩, rfl⟩ | hx) | hx
    · have := planCost_wtop_le v (node S y ks) p hp
      simp only; omega
    · split_ifs at hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := planCost_att_le v N S y ks p hp
        have := hl.1
        simp only; omega
      · simp at hx
    · refine introKids_planCost_le v N S y _ ks [] ?_ x hx
      intro k hk x' hx'
      have := ih k hk (hl.kids k hk) x' hx'
      have := leaves_le_of_mem (S := S) (y := y) hk
      omega

end CT

end Lax689794Proofs.Chars

end

end SourceModule62

-- Lax689794Proofs.Size.Tables
section SourceModule63

/-! ### `Lax689794Proofs.Chars.TablesIntroA` -/

section

/-!
# `introC` preserves well-formedness (work package C6a, part 2): the region results

`WinR`/`KidR` results (the replacement subtrees of a region `W`) are `Loc`, connected, and add exactly the new vertex
`v` to the vertex set (`winR_aux`, `kidR_aux`).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- `k'` is `k` or a version of `k` with `v` added (label between `k.S` and `insert v k.S`). -/
def KR (v : ℕ) (k k' : CT) : Prop :=
  k' = k ∨ (verts k' = insert v (verts k) ∧ k.S ⊆ k'.S ∧ k'.S ⊆ insert v k.S)

theorem mem_verts_of_KR {v : ℕ} {k k' : CT} (h : KR v k k') {u : ℕ} (hu : u ∈ verts k') : u = v ∨ u ∈ verts k := by
  rcases h with rfl | ⟨h, -, -⟩
  · exact Or.inr hu
  · rw [h, Finset.mem_insert] at hu; exact hu

theorem verts_sub_of_KR {v : ℕ} {k k' : CT} (h : KR v k k') : verts k ⊆ verts k' := by
  rcases h with rfl | ⟨h, -, -⟩
  · exact fun _ h => h
  · rw [h]; exact Finset.subset_insert _ _

/-! ## `Loc` is monotone in the boundary -/

mutual
theorem loc_mono {B B' : Finset ℕ} (hB : B ⊆ B') : ∀ q : CT, Loc B q → Loc B' q
  | node S y ks, h => ⟨h.1.trans hB, h.2.1, h.2.2.1, h.2.2.2.1, locL_mono hB ks h.2.2.2.2⟩
theorem locL_mono {B B' : Finset ℕ} (hB : B ⊆ B') : ∀ ks : List CT, LocL B ks → LocL B' ks
  | [], _ => trivial
  | k :: ks, h => ⟨loc_mono hB k h.1, locL_mono hB ks h.2⟩
end

/-! ## splits -/

theorem splits_props {y d1 d2 : List ℕ} {s : ℕ} (hy : typical y = y) (hs : ∀ e ∈ y, s ≤ e)
    (h : (d1, d2) ∈ splits y) :
    typical d1 = d1 ∧ d1 ≠ [] ∧ (∀ e ∈ d1, s ≤ e) ∧ typical d2 = d2 ∧ d2 ≠ [] ∧ (∀ e ∈ d2, s ≤ e) := by
  have hnf : NF y := by rw [← hy]; exact nf_typical y
  have hsp := mem_splits.1 h
  obtain ⟨n1, n2⟩ := nf_of_split hnf hsp
  have hi := isSplit_of_mem_splits h
  refine ⟨typical_of_nf n1, IsSplit.ne_nil_left hi, ?_, typical_of_nf n2, IsSplit.ne_nil_right hi, ?_⟩
  · intro e he
    rcases hsp with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩ <;> exact hs e (List.mem_of_mem_take he)
  · intro e he
    rcases hsp with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩ <;> exact hs e (List.mem_of_mem_drop he)

theorem plus1_props {d : List ℕ} {s : ℕ} (h1 : typical d = d) (h2 : d ≠ []) (h3 : ∀ e ∈ d, s ≤ e) :
    typical (plus1 d) = plus1 d ∧ plus1 d ≠ [] ∧ (∀ e ∈ plus1 d, s + 1 ≤ e) := by
  refine ⟨?_, by simpa [plus1] using h2, ?_⟩
  · unfold plus1; rw [typical_map_add, h1]
  · intro e he
    unfold plus1 at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := h3 x hx; omega

theorem vertsL_KR {v : ℕ} {ks kids : List CT} (h : List.Forall₂ (KR v) ks kids) :
    (∀ u, u ∈ vertsL kids → u = v ∨ u ∈ vertsL ks) ∧ (∀ u, u ∈ vertsL ks → u ∈ vertsL kids) := by
  induction h with
  | nil => simp [vertsL]
  | cons hr _ ih =>
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rw [vertsL, Finset.mem_union] at hu ⊢
      rcases hu with hu | hu
      · rcases mem_verts_of_KR hr hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases ih.1 u hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · rw [vertsL, Finset.mem_union] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (verts_sub_of_KR hr hu)
      · exact Or.inr (ih.2 u hu)

/-! ## the region results -/

mutual
theorem winR_aux_rec (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) : ∀ (t r : CT) (c : Finset ℕ), WinR v t r c →
    Loc B t → Conn t → v ∉ verts t →
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ r.S = insert v t.S
  | node S y ks, r, c, hw, hl, hc, hv => by
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    have hvS : v ∉ S := fun h => hvB (hlS h)
    have hvks : v ∉ vertsL ks := fun h => hv (CT.mem_verts.2 (Or.inr (CT.mem_vertsL.1 h)))
    have hcard : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
    rw [WinR] at hw
    rcases hw with ⟨d1, d2, hsp, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩
    · obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      obtain ⟨p1, p2, p3⟩ := plus1_props t1 n1 e1
      refine ⟨⟨Finset.insert_subset_insert v hlS, p1, p2, fun e he => by have := p3 e he; omega,
        ⟨hlS.trans (Finset.subset_insert _ _), t2, n2, e2, locL_mono (Finset.subset_insert _ _) ks hlks⟩, trivial⟩,
        ⟨⟨hc, trivial⟩, ?_, by simp⟩, ?_, rfl⟩
      · intro k hk u hu huk
        rw [List.mem_singleton] at hk; subst hk
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact absurd huk hv
        · exact hu
      · intro u
        simp only [verts, vertsL, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        tauto
    · obtain ⟨hkl, hkc, hkR, hkv⟩ := kidR_aux_rec v B hvB ks kids cv hk hlks hc.1 hvks
      have hp1 := plus1_props hty hyne hyge
      refine ⟨⟨Finset.insert_subset_insert v hlS, hp1.1, hp1.2.1, fun e he => by have := hp1.2.2 e he; omega, hkl⟩,
        ⟨hkc, ?_, ?_⟩, ?_, rfl⟩
      · intro k' hk' u hu hu'
        obtain ⟨k, hk0, hr⟩ := forall₂_mem_right hkR k' hk'
        rw [Finset.mem_insert] at hu
        rcases mem_verts_of_KR hr hu' with rfl | hu2
        · exact hkv k' hk' hu'
        · rcases hu with rfl | hu
          · exact hkv k' hk' hu'
          · have hh := hc.2.1 k hk0 u hu hu2
            rcases hr with rfl | ⟨-, h1, -⟩
            · exact hh
            · exact h1 hh
      · refine forall₂_pairwise (P := fun a b => ∀ u, u ∈ verts a → u ∈ verts b → u ∈ S) ?_ hkR hc.2.2
        intro a b a' b' ha hb hab u h1 h2
        rcases mem_verts_of_KR ha h1 with rfl | h1
        · exact Finset.mem_insert_self _ _
        · rcases mem_verts_of_KR hb h2 with rfl | h2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hab u h1 h2)
      · intro u
        rw [verts, verts, Finset.mem_union, Finset.mem_union, Finset.mem_insert]
        obtain ⟨h1, h2⟩ := vertsL_KR hkR
        have a1 := h1 u
        have a2 := h2 u
        tauto
theorem kidR_aux_rec (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) : ∀ (ks kids : List CT) (c : Finset ℕ), KidR v ks kids c →
    LocL B ks → ConnL ks → v ∉ vertsL ks →
    LocL (insert v B) kids ∧ ConnL kids ∧ List.Forall₂ (KR v) ks kids ∧ (∀ k' ∈ kids, v ∈ verts k' → v ∈ k'.S)
  | [], kids, c, hk, _, _, _ => by
    rw [KidR] at hk
    obtain ⟨rfl, -⟩ := hk
    exact ⟨trivial, trivial, List.Forall₂.nil, by simp⟩
  | k :: ks, kids, c, hk, hl, hc, hv => by
    rw [KidR] at hk
    obtain ⟨k', kids', c1, c2, rfl, -, hk1, hk2⟩ := hk
    have hvk : v ∉ verts k := fun h => hv (by rw [vertsL]; exact Finset.mem_union_left _ h)
    have hvks : v ∉ vertsL ks := fun h => hv (by rw [vertsL]; exact Finset.mem_union_right _ h)
    obtain ⟨l2, c2', r2, s2⟩ := kidR_aux_rec v B hvB ks kids' c2 hk2 hl.2 hc.2 hvks
    rcases hk1 with ⟨rfl, -⟩ | hw
    · refine ⟨⟨loc_mono (Finset.subset_insert _ _) _ hl.1, l2⟩, ⟨hc.1, c2'⟩, List.Forall₂.cons (Or.inl rfl) r2, ?_⟩
      intro q hq hvq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hvq hvk
      · exact s2 q hq hvq
    · obtain ⟨l1, c1', v1, s1⟩ := winR_aux_rec v B hvB k k' c1 hw hl.1 hc.1 hvk
      refine ⟨⟨l1, l2⟩, ⟨c1', c2'⟩, List.Forall₂.cons (Or.inr ⟨?_, ?_, ?_⟩) r2, ?_⟩
      · ext u; rw [Finset.mem_insert]; exact v1 u
      · rw [s1]; exact Finset.subset_insert _ _
      · rw [s1]
      · intro q hq hvq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [s1]; exact Finset.mem_insert_self _ _
        · exact s2 q hq hvq
end

theorem winR_aux_pair : (type_of% @winR_aux_rec) ∧ (type_of% @kidR_aux_rec) :=
  ⟨@winR_aux_rec, @kidR_aux_rec⟩

theorem winR_aux : type_of% @winR_aux_rec := winR_aux_pair.1

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesIntroB` -/

section

/-!
# `introC` preserves well-formedness (part 3): new branches, top plans, and the whole of `IR`
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem chain_sub {X : Finset ℕ} : ∀ {rest : List (Finset ℕ)}, (X :: rest).IsChain (fun X Y => Y ⊂ X) →
    ∀ Y ∈ rest, Y ⊆ X := by
  intro rest
  induction rest generalizing X with
  | nil => intro _ Y hY; simp at hY
  | cons Z rest ih =>
    intro h Y hY
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hY with rfl | hY
    · exact h.1.subset
    · exact (ih h.2 Y hY).trans h.1.subset

theorem ps_aux (v : ℕ) (B M : Finset ℕ) : ∀ (chain : List (Finset ℕ)) (σ : Finset ℕ),
    (∀ X ∈ chain, X ⊆ σ) → chain.IsChain (fun X Y => Y ⊂ X) → M ⊆ chain.getLastD σ → v ∉ σ → σ ⊆ B →
    Loc (insert v B) (pathSubtree v chain M) ∧ Conn (pathSubtree v chain M) ∧
      verts (pathSubtree v chain M) ⊆ insert v (pathSubtree v chain M).S ∧
      (pathSubtree v chain M).S ⊆ insert v σ ∧ v ∈ verts (pathSubtree v chain M)
  | [], σ, hX, hch, hM, hvσ, hσB => by
    rw [pathSubtree_nil]
    have hMσ : M ⊆ σ := by simpa using hM
    refine ⟨⟨Finset.insert_subset_insert v (hMσ.trans hσB), typical_singleton _, by simp, ?_, trivial⟩, ⟨trivial, by simp, by simp⟩, ?_, ?_, ?_⟩
    · intro e he; simp at he; subst he; exact Finset.card_insert_le _ _
    · intro u hu
      simp only [verts, vertsL, Finset.union_empty] at hu
      show u ∈ insert v (insert v M)
      exact Finset.mem_insert_of_mem hu
    · show insert v M ⊆ insert v σ
      exact Finset.insert_subset_insert v hMσ
    · simp [verts, vertsL]
  | X :: rest, σ, hX, hch, hM, hvσ, hσB => by
    rw [pathSubtree_cons]
    have hXσ : X ⊆ σ := hX X (by simp)
    have hrest : ∀ Y ∈ rest, Y ⊆ X := chain_sub hch
    have hch' : rest.IsChain (fun X Y => Y ⊂ X) := by
      cases rest with
      | nil => exact List.IsChain.nil
      | cons Y r => exact (List.isChain_cons_cons.1 hch).2
    have hM' : M ⊆ rest.getLastD X := by rwa [List.getLastD_cons] at hM
    obtain ⟨l, c, hv1, hs, hvv⟩ := ps_aux v B M rest X hrest hch' hM' (fun h => hvσ (hXσ h)) (hXσ.trans hσB)
    refine ⟨⟨(hXσ.trans hσB).trans (Finset.subset_insert v B), typical_singleton _, by simp, ?_, l, trivial⟩,
      ⟨⟨c, trivial⟩, ?_, by simp⟩, ?_, ?_, ?_⟩
    · intro e he; simp at he; omega
    · intro k hk u hu huk
      rw [List.mem_singleton] at hk; subst hk
      rcases Finset.mem_insert.1 (hv1 huk) with rfl | h
      · exact absurd (hXσ hu) hvσ
      · exact h
    · intro u hu
      simp only [verts, vertsL, Finset.union_empty, Finset.mem_union] at hu
      show u ∈ insert v X
      rcases hu with hu | hu
      · exact Finset.mem_insert_of_mem hu
      · rcases Finset.mem_insert.1 (hv1 hu) with rfl | h
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.1 (hs h) with rfl | h'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem h'
    · exact hXσ.trans (Finset.subset_insert _ _)
    · exact mem_verts.2 (Or.inr ⟨_, List.mem_singleton_self _, hvv⟩)

theorem wtopR_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) {t r : CT} {c : Finset ℕ} (hw : WtopR v t r c)
    (hl : Loc B t) (hc : Conn t) (hv : v ∉ verts t) :
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  cases t with
  | node S y ks =>
    rw [WtopR] at hw
    rcases hw with hw | ⟨d1, d2, X, hsp, hX, rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := winR_aux v B hvB _ r c hw hl hc hv
      exact ⟨a1, a2, a3, by rw [a4]; exact Finset.subset_insert _ _, by rw [a4]⟩
    · obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
      obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      obtain ⟨lX, cX, vX, sX⟩ := winR_aux v B hvB (node S d2 ks) X c hX ⟨hlS, t2, n2, e2, hlks⟩ hc hv
      refine ⟨⟨hlS.trans (Finset.subset_insert _ _), t1, n1, e1, lX, trivial⟩, ⟨⟨cX, trivial⟩, ?_, by simp⟩, ?_,
        Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · intro k hk u hu huk
        rw [List.mem_singleton] at hk; subst hk
        rw [sX]; exact Finset.mem_insert_of_mem hu
      · intro u
        have := vX u
        simp only [verts, vertsL, Finset.union_empty, Finset.mem_union] at this ⊢
        tauto

theorem attR_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) {t r : CT} (hw : AttR v N t r)
    (hl : Loc B t) (hc : Conn t) (hv : v ∉ verts t) :
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  cases t with
  | node S y ks =>
    rw [AttR] at hw
    obtain ⟨chain, M, hcm, hr⟩ := hw
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    obtain ⟨hX, hch, hNM, hM⟩ := mem_allChains.1 hcm
    have hvS : v ∉ S := fun h => hvB (hlS h)
    obtain ⟨lbr, cbr, hbrv, hbrS, hvbr⟩ := ps_aux v B M chain S (fun X h => (hX X h).2) hch hM hvS hlS
    set br := pathSubtree v chain M with hbr
    have hcS : KidsConn S ks := hc
    have hvks : ∀ k ∈ ks, v ∉ verts k := fun k hk h => hv (mem_verts.2 (Or.inr ⟨k, hk, h⟩))
    have hbr1 : ∀ u ∈ S, u ∈ verts br → u ∈ br.S := by
      intro u hu hub
      rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
      · exact absurd hu hvS
      · exact h
    have hbr2 : ∀ k ∈ ks, ∀ u, u ∈ verts k → u ∈ verts br → u ∈ S := by
      intro k hk u huk hub
      rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
      · exact absurd huk (hvks k hk)
      · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
        · exact absurd huk (hvks k hk)
        · exact h'
    have hlks' : ∀ k ∈ ks, Loc (insert v B) k := fun k hk =>
      loc_mono (Finset.subset_insert _ _) k (LocL_iff.1 hlks k hk)
    rcases hr with rfl | ⟨d1, d2, hsp, rfl⟩
    · refine ⟨⟨hlS.trans (Finset.subset_insert _ _), hty, hyne, hyge, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
        Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · rw [LocL_iff]
        intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · exact hlks' k hk
        · rw [List.mem_singleton] at hk; subst hk; exact lbr
      · rw [ConnL_iff]
        intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · exact (ConnL_iff.1 hcS.1) k hk
        · rw [List.mem_singleton] at hk; subst hk; exact cbr
      · intro k hk u hu huk
        rcases List.mem_append.1 hk with hk | hk
        · exact hcS.2.1 k hk u hu huk
        · rw [List.mem_singleton] at hk; subst hk; exact hbr1 u hu huk
      · rw [List.pairwise_append]
        refine ⟨hcS.2.2, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb u hua hub
        rw [List.mem_singleton] at hb; subst hb
        exact hbr2 a ha u hua hub
      · intro u
        rw [mem_verts, mem_verts]
        constructor
        · rintro (h | ⟨k, hk, huk⟩)
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.1 hk with hk | hk
            · exact Or.inr (Or.inr ⟨k, hk, huk⟩)
            · rw [List.mem_singleton] at hk; subst hk
              rcases Finset.mem_insert.1 (hbrv huk) with rfl | h
              · exact Or.inl rfl
              · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
                · exact Or.inl rfl
                · exact Or.inr (Or.inl h')
        · rintro (rfl | h | ⟨k, hk, huk⟩)
          · exact Or.inr ⟨br, List.mem_append_right _ (List.mem_singleton_self _), hvbr⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, List.mem_append_left _ hk, huk⟩
    · obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      have hk2 : Loc (insert v B) (node S d2 ks) := ⟨hlS.trans (Finset.subset_insert _ _), t2, n2, e2,
        locL_mono (Finset.subset_insert _ _) ks hlks⟩
      refine ⟨⟨hlS.trans (Finset.subset_insert _ _), t1, n1, e1, lbr, hk2, trivial⟩,
        ⟨⟨cbr, hc, trivial⟩, ?_, ?_⟩, ?_, Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · intro k hk u hu huk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hbr1 u hu huk
        · rw [List.mem_singleton] at hk; subst hk
          exact hu
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro b hb u hub hub2
        rw [List.mem_singleton] at hb; subst hb
        rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
        · exact absurd hub2 hv
        · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
          · exact absurd hub2 hv
          · exact h'
      · intro u
        simp only [verts, vertsL, Finset.union_empty, Finset.mem_union]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · rcases Finset.mem_insert.1 (hbrv h) with rfl | h
            · exact Or.inl rfl
            · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (rfl | h | h)
          · exact Or.inr (Or.inl hvbr)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))

theorem ir_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    Loc B t → Conn t → v ∉ verts t →
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  induction h with
  | top hw _ => intro hl hc hv; exact wtopR_aux v B hvB hw hl hc hv
  | att _ hw => intro hl hc hv; exact attR_aux v B hvB N hw hl hc hv
  | @kid S y pre k post r' hir ih =>
    intro hl hc hv
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    have hcS : KidsConn S (pre ++ k :: post) := hc
    have hvS : v ∉ S := fun h => hvB (hlS h)
    have hvks : ∀ q ∈ pre ++ k :: post, v ∉ verts q := fun q hq h => hv (mem_verts.2 (Or.inr ⟨q, hq, h⟩))
    have hlk : Loc B k := LocL_iff.1 hlks k (by simp)
    have hck : Conn k := ConnL_iff.1 hcS.1 k (by simp)
    obtain ⟨lr, cr, vr, s1, s2⟩ := ih hlk hck (hvks k (by simp))
    have hlks' : ∀ q ∈ pre ++ k :: post, Loc (insert v B) q := fun q hq =>
      loc_mono (Finset.subset_insert _ _) q (LocL_iff.1 hlks q hq)
    refine ⟨⟨hlS.trans (Finset.subset_insert _ _), hty, hyne, hyge, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
      Finset.Subset.refl _, Finset.subset_insert _ _⟩
    · rw [LocL_iff]
      intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hlks' q (by simp [hq])
      · exact lr
      · exact hlks' q (by simp [hq])
    · rw [ConnL_iff]
      intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact ConnL_iff.1 hcS.1 q (by simp [hq])
      · exact cr
      · exact ConnL_iff.1 hcS.1 q (by simp [hq])
    · intro q hq u hu huq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hcS.2.1 q (by simp [hq]) u hu huq
      · rcases (vr u).1 huq with rfl | hh
        · exact absurd hu hvS
        · exact s1 (hcS.2.1 k (by simp) u hu hh)
      · exact hcS.2.1 q (by simp [hq]) u hu huq
    · have hp := hcS.2.2
      rw [List.pairwise_append] at hp ⊢
      obtain ⟨hp1, hp2, hp3⟩ := hp
      rw [List.pairwise_cons] at hp2 ⊢
      refine ⟨hp1, ⟨?_, hp2.2⟩, ?_⟩
      · intro b hb u hur hub
        rcases (vr u).1 hur with rfl | hh
        · exact absurd hub (hvks b (by simp [hb]))
        · exact hp2.1 b hb u hh hub
      · intro a ha b hb u hua hub
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · rcases (vr u).1 hub with rfl | hh
          · exact absurd hua (hvks a (by simp [ha]))
          · exact hp3 a ha k (by simp) u hua hh
        · exact hp3 a ha b (by simp [hb]) u hua hub
    · intro u
      rw [mem_verts, mem_verts]
      constructor
      · rintro (h | ⟨q, hq, huq⟩)
        · exact Or.inr (Or.inl h)
        · rw [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact Or.inr (Or.inr ⟨q, by simp [hq], huq⟩)
          · rcases (vr u).1 huq with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨k, by simp, h⟩)
          · exact Or.inr (Or.inr ⟨q, by simp [hq], huq⟩)
      · rintro (rfl | h | ⟨q, hq, huq⟩)
        · exact Or.inr ⟨r', by simp, (vr _).2 (Or.inl rfl)⟩
        · exact Or.inl h
        · rw [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact Or.inr ⟨q, by simp [hq], huq⟩
          · exact Or.inr ⟨r', by simp, (vr _).2 (Or.inr huq)⟩
          · exact Or.inr ⟨q, by simp [hq], huq⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.Tables` -/

section

/-!
# `tables_wf` (work package C6a) and the unconditional table-size bounds

* `introC_wf` : introducing a new vertex `v ∉ B` keeps characteristics well-formed (`Wf B kmax → Wf (insert v B) kmax`),
  via the description `IR` of the results and `ir_aux` (`TablesIntroB`), then `good_norm`/`conn_norm`/`verts_norm`.
* `tables_wf`, `tablesWf : TablesWf` (the hypothesis of `CountTables`), and the unconditional
  `tables_length_le'`, `tables_length_le_of_width'`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem CT.introC_wf {B : Finset ℕ} {kmax v : ℕ} {N : Finset ℕ} {a c : CT} (hvB : v ∉ B) (ha : Wf B kmax a)
    (hc : c ∈ introC kmax v N a) : Wf (insert v B) kmax c := by
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hc
  have hv : v ∉ verts a := by rw [ha.verts_eq]; exact hvB
  obtain ⟨lr, cr, vr, -, -⟩ := ir_aux v B hvB N hr (loc_of_good a ha.good) ha.conn hv
  refine ⟨?_, good_norm r lr cr, conn_norm r cr, hk⟩
  rw [verts_norm]
  ext u
  rw [Finset.mem_insert, vr, ha.verts_eq]

theorem wf_start (kmax : ℕ) : CT.Wf ∅ kmax CT.start := by
  refine ⟨by simp [CT.start, verts, vertsL], ?_, ?_, by simp [CT.start, maxEntry, maxEntryL]⟩
  · refine ⟨Finset.Subset.refl _, typical_singleton 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [CT.start, GoodL]
  · simp [CT.start, Conn, ConnL]

/-- **The table entries are well-formed characteristics of the bag.** -/
theorem tables_wf {adj : Adj} {k : ℕ} : ∀ {nt : NT}, nt.Good adj → ∀ c ∈ tables adj k nt,
    CT.Wf nt.bag (k + 1) c
  | .leaf, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    exact wf_start _
  | .forget x c, hg, q, hq => by
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    exact CT.forgetC_wf (tables_wf hg.2 q0 hq0)
  | .join a b, hg, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨ca, hca, cb, hcb, hq⟩ := hq
    have h1 := tables_wf hga ca hca
    have h2 := tables_wf hgb cb hcb
    rw [← hab] at h2
    exact CT.joinC_wf h1 h2 hq
  | .intro v c, hg, q, hq => by
    obtain ⟨hvB, -, -, hgc⟩ := hg
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    exact CT.introC_wf hvB (tables_wf hgc q0 hq0) hq

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.Tables` -/

section

/-!
# Size bounds (P1), part 4: table sizes, with the intermediate (pre-`dedup`) lists

`x := k + 2`.  For a good nice tree `nt` all of whose bags have at most `k + 2` vertices:

* `tables_length_le_pow`  : `|tables adj k nt| ≤ 2^(96 x^3)` (`tables` is duplicate-free, so this is the counting bound);
* `introC_length_le`     : `|introC (k+1) v N t| ≤ 2^(64 (b + k + 3)^3)` for `t ∈ tables adj k c`, `b = |c.bag|`;
* `forgetTable_pre_le`, `introTable_pre_le`, `joinTable_pre_le` : the lists *before* `dedup` are at most `2^(2000 x^3)`
  (the quadratic `dedup` then costs at most `2^(4000 x^3)` comparisons).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- Width hereditary along the children. -/
theorem NT.width_intro {v : ℕ} {c : NT} {w : ℕ} (h : (NT.intro v c).toRT.Width w) : c.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_forget {v : ℕ} {c : NT} {w : ℕ} (h : (NT.forget v c).toRT.Width w) : c.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_join_left {a b : NT} {w : ℕ} (h : (NT.join a b).toRT.Width w) : a.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_join_right {a b : NT} {w : ℕ} (h : (NT.join a b).toRT.Width w) : b.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

end Lax689794Proofs.Chars

end

end SourceModule63

-- Lax689794Proofs.Size.Statements
section SourceModule66

/-! ### `Lax689794Proofs.Size.RealD` -/

section

/-!
# Size bounds (P1), part 10: sizes of real trees (3): merging, `realIntro`, `realJoin`

* `mergeChain_chsz_le` : merging two chains along a lattice path produces a chain of size `≤ chsz na + chsz nb`
  (at most `|na| + |nb| - 1` nodes, and each junk subtree is taken at most once: the first-visit indices along a
  monotone path are distinct);
* `mergeAR_nsz_le`, `mergeReal_size_le` : `(mergeReal B ta tb target).size ≤ ta.size + tb.size`;
* `realJoin_size_le`, `realIntro_size_le`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## lattice chains -/

theorem chain_len_le : ∀ (P : List (ℕ × ℕ)) (p : ℕ × ℕ), (p :: P).IsChain LStep →
    ∀ x ∈ (p :: P).getLast?, (p :: P).length + p.1 + p.2 ≤ x.1 + x.2 + 1
  | [], p, _, x, hx => by
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx; simp; omega
  | q :: P, p, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    have h1 := chain_len_le P q h.2 x (by simpa using hx)
    have h2 : p.1 + p.2 + 1 ≤ q.1 + q.2 := by
      rcases h.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    simp only [List.length_cons] at h1 ⊢
    omega

/-- The path of an `IsLatticePath` has at most `|a| + |b|` elements (more precisely `|a|+|b|-1`). -/
theorem IsLatticePath.length_le {a b : List ℕ} {P : List (ℕ × ℕ)} (h : IsLatticePath a b P) :
    P.length ≤ (a.length - 1) + (b.length - 1) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases P with
  | nil => simp at h1
  | cons p P =>
    have hp : p = (0, 0) := by simpa using h1
    subst hp
    have := chain_len_le P (0, 0) h3 (a.length - 1, b.length - 1) h2
    simp only at this
    omega

/-! ## the junk budget along a path -/

def CNode.junkAt (ns : List CNode) (i : ℕ) : ℕ := (ns.map CNode.jsz).getD i 0

theorem jsz_getD (ns : List CNode) (i : ℕ) : (ns.getD i ⟨∅, []⟩).jsz = CNode.junkAt ns i := by
  unfold CNode.junkAt
  by_cases hi : i < ns.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [CNode.jsz]

/-- `A n = Σ_{i<n} junkAt ns i`. -/
def junkPre (ns : List CNode) (n : ℕ) : ℕ := ((ns.map CNode.jsz).take n).sum

theorem junkPre_succ (ns : List CNode) (n : ℕ) : junkPre ns (n + 1) = junkPre ns n + CNode.junkAt ns n := by
  unfold junkPre CNode.junkAt
  set l := ns.map CNode.jsz
  by_cases hn : n < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem hn]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact List.sum_take_succ l n hn
  · have h1 : l.take (n + 1) = l.take n := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [h1, List.getD_eq_default _ _ (by omega)]
    simp

theorem junkPre_le (ns : List CNode) (n : ℕ) : junkPre ns n ≤ (ns.map CNode.jsz).sum := by
  unfold junkPre
  have := congrArg List.sum (List.take_append_drop n (ns.map CNode.jsz))
  rw [List.sum_append] at this
  omega

theorem mergeChain_jsz (na nb : List CNode) : ∀ (P : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (match prev with | none => P.IsChain LStep | some p => (p :: P).IsChain LStep) →
    ((mergeChain na nb prev P).map CNode.jsz).sum + junkPre na (prev.elim 0 (fun p => p.1 + 1)) +
      junkPre nb (prev.elim 0 (fun p => p.2 + 1)) ≤ (na.map CNode.jsz).sum + (nb.map CNode.jsz).sum
  | [], prev, _ => by
    have h1 := junkPre_le na (prev.elim 0 (fun p => p.1 + 1))
    have h2 := junkPre_le nb (prev.elim 0 (fun p => p.2 + 1))
    simp only [mergeChain, List.map_nil, List.sum_nil]
    omega
  | (i, j) :: rest, prev, hc => by
    have hrest : (match some (i, j) with | none => rest.IsChain LStep | some p => (p :: rest).IsChain LStep) := by
      rcases prev with _ | p
      · simpa using hc
      · simp only [] at hc ⊢
        rw [List.isChain_cons_cons] at hc
        exact hc.2
    have ih := mergeChain_jsz na nb rest (some (i, j)) hrest
    simp only [Option.elim] at ih
    have hA := junkPre_succ na i
    have hB := junkPre_succ nb j
    have hia := jsz_getD na i
    have hjb := jsz_getD nb j
    unfold CNode.jsz at hia hjb
    simp only [mergeChain, List.map_cons, List.sum_cons, CNode.jsz, List.map_append, List.sum_append]
    rcases prev with _ | ⟨p, q⟩
    · simp only [Option.elim, if_true, junkPre, List.take_zero, List.sum_nil]
      omega
    · simp only [] at hc
      rw [List.isChain_cons_cons] at hc
      have hL := hc.1
      simp only [LStep] at hL
      simp only [Option.elim]
      rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp at hia hjb ⊢ <;> omega

theorem mergeChain_length' (na nb : List CNode) : ∀ (P : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev P).length = P.length
  | [], _ => by simp [mergeChain]
  | (i, j) :: rest, prev => by
    simp only [mergeChain, List.length_cons, mergeChain_length' na nb rest]

theorem mergeChain_chsz_le {na nb : List CNode} {P : List (ℕ × ℕ)}
    (hP : IsLatticePath (na.map fun n => n.bag.card) (nb.map fun n => n.bag.card) P) :
    chsz (mergeChain na nb none P) ≤ chsz na + chsz nb := by
  have hlen := hP.length_le
  simp only [List.length_map] at hlen
  have hne : P ≠ [] := by
    intro h; have := hP.1; simp [h] at this
  have h1 := mergeChain_jsz na nb P none (show P.IsChain LStep from hP.2.2)
  simp only [Option.elim, junkPre, List.take_zero, List.sum_nil, add_zero] at h1
  have hl : (mergeChain na nb none P).length = P.length := mergeChain_length' _ _ _ _
  have hpos : 0 < P.length := List.length_pos_iff.2 hne
  unfold chsz
  rw [hl]
  omega

mutual
theorem mergeAR_nsz_le_rec : ∀ (a b : AR) (c : CT) (r : AR), mergeAR a b c = some r → r.nsz ≤ a.nsz + b.nsz
  | .run S na ka, .run S' nb kb, .node S'' ty tk, r, h => by
    simp only [mergeAR] at h
    split at h
    · simp at h
    · rename_i path hp
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := mergeKids_nszL_le_rec ka kb tk ks hks
      have h2 := mergeChain_chsz_le (findPath_spec hp).1
      simp only [AR.nsz]
      omega
theorem mergeKids_nszL_le_rec : ∀ (ka kb : List AR) (tk : List CT) (ks : List AR),
    mergeKids ka kb tk = some ks → AR.nszL ks ≤ AR.nszL ka + AR.nszL kb
  | [], [], [], ks, h => by
    simp only [mergeKids, Option.some.injEq] at h; subst h; simp [AR.nszL]
  | a :: as, b :: bs, t :: ts, ks, h => by
    simp only [mergeKids] at h
    obtain ⟨r, hr, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h2
    have h1 := mergeAR_nsz_le_rec a b t r hr
    have h3 := mergeKids_nszL_le_rec as bs ts l hl
    simp only [AR.nszL]
    omega
  | [], [], _ :: _, _, h => by simp [mergeKids] at h
  | [], _ :: _, _, _, h => by simp [mergeKids] at h
  | _ :: _, [], _, _, h => by simp [mergeKids] at h
  | _ :: _, _ :: _, [], _, h => by simp [mergeKids] at h
end

theorem mergeAR_nsz_le_pair : (type_of% @mergeAR_nsz_le_rec) ∧ (type_of% @mergeKids_nszL_le_rec) :=
  ⟨@mergeAR_nsz_le_rec, @mergeKids_nszL_le_rec⟩

theorem mergeAR_nsz_le : type_of% @mergeAR_nsz_le_rec := mergeAR_nsz_le_pair.1

/-- **`mergeReal` produces a tree of at most `|ta| + |tb|` nodes.** -/
theorem mergeReal_size_le {B : Finset ℕ} {ta tb t : RT} {target : CT} (h : mergeReal B ta tb target = some t) :
    t.size ≤ ta.size + tb.size := by
  unfold mergeReal at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [toRT_size]
  have h1 := mergeAR_nsz_le _ _ _ r hr
  have h2 := analyze_nsz_le B ta
  have h3 := analyze_nsz_le B tb
  omega

theorem realJoin_size_le {kmax : ℕ} {B : Finset ℕ} {ta tb t : RT} {target : CT}
    (h : realJoin kmax B ta tb target = some t) : t.size ≤ ta.size + tb.size := by
  unfold realJoin at h
  obtain ⟨d, -, hd⟩ := Option.bind_eq_some_iff.1 h
  exact mergeReal_size_le hd

/-- **`realIntro` adds at most `leaves + b + 3` nodes** (`b` bounds the labels of the characteristic of `t`). -/
theorem realIntro_size_le {kmax v : ℕ} {N B : Finset ℕ} {t t' : RT} {target : CT} {b : ℕ}
    (hb : LB b (t.char B)) (h : realIntro kmax v N B t target = some t') :
    t'.size ≤ t.size + (leaves (t.char B) + b + 3) := by
  unfold realIntro at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some hr
  have h1 := applyPlan_size_le v N B r.1 r.2.1 t
  have h2 := planCost_le_of_mem_introPlans v N (b := b) (t.char B) hb r hmem
  omega

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealE` -/

section

/-!
# Size bounds (P1), part 11: `extract_size_le`

For a good nice tree `nt` whose bags have at most `k + 2` vertices (`nt.toRT.Width (k + 1)`), every real tree returned by
`extract adj k nt c` has at most `(2k + 8) · |nt|` nodes: a leaf gives 1 node, a forget node none, an introduce node at
most `leaves + b + 3 ≤ 2k + 8` (region cuts + new branch), a join node adds the sizes (`mergeReal_size_le`).

**Repair of `Machine.lean`'s `extract_size_le`**: the hypothesis `nt.toRT.Width (k + 1)` is needed (otherwise the bags,
hence `b`, are unbounded); the constant `4 * (k + 3)` is kept as a corollary (`extract_size_le`) since `2k + 8 ≤ 4(k+3)`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem extract_size_aux {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → nt.toRT.Width (k + 1) → ∀ c ∈ tables adj k nt,
      ∀ t, extract adj k nt c = some t → t.size ≤ (2 * k + 8) * nt.size
  | .leaf, _, _, _, c, hc, t, ht => by
    simp only [extract, Option.some.injEq] at ht
    subst ht
    simp [size_node', NT.size]
  | .forget x c, hg, hW, hw, q, hq, t, ht => by
    simp only [extract] at ht
    obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
    by_cases he : CT.forgetC x q1 = q
    · simp only [he, if_true] at hf
      have := extract_size_aux hs hg.2 hW (NT.width_forget hw) q1 hq1 t hf
      simp only [NT.size]
      nlinarith
    · simp [he] at hf
  | .join a b, hg, hW, hw, q, hq, t, ht => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    simp only [extract] at ht
    obtain ⟨ca, hca, hf⟩ := findSome_sound ht
    obtain ⟨cb, hcb, hf'⟩ := findSome_sound hf
    by_cases he : q ∈ CT.joinC (k + 1) ca cb
    · simp only [he, if_true] at hf'
      rcases hea : extract adj k a ca with _ | ta
      · simp [hea] at hf'
      rcases heb : extract adj k b cb with _ | tb
      · simp [hea, heb] at hf'
      simp only [hea, heb, Option.bind_some] at hf'
      have h1 := extract_size_aux hs hga hWa (NT.width_join_left hw) ca hca ta hea
      have h2 := extract_size_aux hs hgb hWb (NT.width_join_right hw) cb hcb tb heb
      have h3 := realJoin_size_le hf'
      simp only [NT.size]
      nlinarith
    · simp [he] at hf'
  | .intro v c, hg, hW, hw, q, hq, t, ht => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hwc := NT.width_intro hw
    have hB : c.bag.card ≤ k + 2 := bag_card_le_of_width hwc
    simp only [extract] at ht
    obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
    by_cases he : q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q1
    · simp only [he, if_true] at hf
      rcases hea : extract adj k c q1 with _ | t0
      · simp [hea] at hf
      simp only [hea, Option.bind_some] at hf
      have ih := extract_size_aux hs hgc hWc hwc q1 hq1 t0 hea
      obtain ⟨-, hsp⟩ := extract_all hs hgc hWc q1 hq1
      obtain ⟨-, d0⟩ := hsp t0 hea
      have hwf := tables_wf hgc q1 hq1
      have hLB : LB c.bag.card (t0.char c.bag) :=
        (DomC.LB_iff d0).2 (LB.of_good hwf.good)
      have hl : leaves (t0.char c.bag) ≤ c.bag.card + 1 := by
        rw [d0.leaves_eq]; exact hwf.leaves_le
      have h3 := realIntro_size_le hLB hf
      simp only [NT.size]
      nlinarith
    · simp [he] at hf

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealF` -/

section

/-!
# Size bounds (P1), part 13: cell sizes of real trees, and the final `extract` bounds

`rvsz` is the number of cells of the cons-tree view of a real tree
(`encRT (node X ks) = cons (list X) (list of kids)`); if all bags have at most `β` vertices,
`vsz t + 1 ≤ size t · (2β + 4)` (`rvsz_le`).  Combined with `extract_size_aux` and the width `≤ k` of the extracted
trees (`extract_all`), `extract_vsz_le` bounds the cell size of `extract`'s result by
`(2k + 8)(2k + 6) · |nt|`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

mutual
/-- Number of cells of the cons-tree view of a real tree. -/
def rvsz : RT → ℕ
  | .node X ks => (2 * X.card + 1) + rvszL ks + 1
def rvszL : List RT → ℕ
  | [] => 1
  | k :: ks => rvsz k + rvszL ks + 1
end

theorem rvszL_eq : ∀ ks : List RT, rvszL ks = 1 + (ks.map (fun k => rvsz k + 1)).sum
  | [] => by simp [rvszL]
  | k :: ks => by simp [rvszL, rvszL_eq ks]; omega

theorem rvsz_le {β : ℕ} : ∀ t : RT, (∀ X ∈ t.bags, X.card ≤ β) → rvsz t + 1 ≤ t.size * (2 * β + 4) := by
  intro t
  induction t using RT.ind with
  | h X ks ih =>
    intro hb
    have hX : X.card ≤ β := hb X (by simp [RT.bags])
    have hk : ∀ k ∈ ks, rvsz k + 1 ≤ k.size * (2 * β + 4) := by
      intro k hk
      refine ih k hk (fun Y hY => hb Y ?_)
      have : ∃ (pre : List (Finset ℕ)), True := ⟨[], trivial⟩
      simp only [RT.bags, List.mem_cons]
      right
      have hall : ∀ ks' : List RT, k ∈ ks' → ∀ Y ∈ k.bags, Y ∈ RT.bagsL ks' := by
        intro ks'
        induction ks' with
        | nil => intro h; simp at h
        | cons a l ihl =>
          intro h Y hY
          simp only [RT.bagsL, List.mem_append]
          rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl hY
          · exact Or.inr (ihl h Y hY)
      exact hall ks hk Y hY
    have hsum : ((ks.map (fun k => rvsz k + 1)).sum) ≤ (ks.map (fun k => k.size * (2 * β + 4))).sum := by
      apply List.sum_le_sum
      intro k0 hk0
      have := hk k0 hk0
      omega
    have hsz : (ks.map (fun k => k.size * (2 * β + 4))).sum = (ks.map RT.size).sum * (2 * β + 4) :=
      List.sum_map_mul_right ..
    have hv : rvsz (RT.node X ks) = 2 * X.card + 2 + rvszL ks := by simp [rvsz]; omega
    rw [hv, rvszL_eq, size_node']
    nlinarith

/-- The cell size of the tree returned by `extract`. -/
theorem extract_vsz_le {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) (hw : nt.toRT.Width (k + 1)) : ∀ c ∈ tables adj k nt, ∀ t, extract adj k nt c = some t →
      rvsz t ≤ (2 * k + 8) * (2 * k + 6) * nt.size := by
  intro c hc t ht
  have hsz := extract_size_aux hs hg hW hw c hc t ht
  obtain ⟨-, hsp⟩ := extract_all hs hg hW c hc
  obtain ⟨hp, -⟩ := hsp t ht
  have hb : ∀ X ∈ t.bags, X.card ≤ k + 1 := hp.2
  have := rvsz_le (β := k + 1) t hb
  calc rvsz t ≤ t.size * (2 * (k + 1) + 4) := by omega
    _ ≤ ((2 * k + 8) * nt.size) * (2 * (k + 1) + 4) := Nat.mul_le_mul_right _ hsz
    _ = (2 * k + 8) * (2 * k + 6) * nt.size := by ring

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.Statements` -/

end SourceModule66

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

/-! ## `RT` -/

theorem sz_rt_node (X : Finset ℕ) (ks : List RT) : sz (RT.node X ks) = sz X + sz ks + 1 := by
  simp only [sz, toVal_rt, Val.size]

theorem sz_rtl_of (ks : List RT) (h : ∀ k ∈ ks, sz k = rvsz k) : sz ks = rvszL ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [sz_cons, h k (by simp), ih (fun k hk => h k (by simp [hk]))]
    simp [rvszL]

/-- **`sz` of a real tree is P1's cell count `rvsz`.** -/
theorem sz_rt_eq (t : RT) : sz t = rvsz t := by
  induction t using RT.ind with
  | h X ks ih =>
    rw [sz_rt_node, sz_finset, sz_rtl_of ks ih]
    simp only [rvsz]

theorem size_le_sz (t : RT) : t.size ≤ sz t := by
  have hL : ∀ ks : List RT, (∀ k ∈ ks, k.size ≤ sz k) → RT.sizeL ks ≤ sz ks := by
    intro ks
    induction ks with
    | nil => intro _; simp [RT.sizeL]
    | cons k ks ih =>
      intro h
      have := h k (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [sz_cons]; simp only [RT.sizeL]; omega
  induction t using RT.ind with
  | h X ks ih =>
    have := hL ks ih
    rw [sz_rt_node]; simp only [RT.size]
    have := sz_pos X
    omega

/-- Cell form of `extract_vsz_le`. -/
theorem extract_sz_le {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) (hw : nt.toRT.Width (k + 1)) : ∀ c ∈ tables adj k nt, ∀ t, extract adj k nt c = some t →
      sz t ≤ (2 * k + 8) * (2 * k + 6) * nt.size := by
  intro c hc t ht; rw [sz_rt_eq]; exact extract_vsz_le hs hg hW hw c hc t ht

/-! ## `NT` -/

/-- Number of non-leaf nodes. -/
def _root_.Lax689794Proofs.Trees.NT.inner : NT → ℕ
  | .leaf => 0
  | .intro _ c => c.inner + 1
  | .forget _ c => c.inner + 1
  | .join a b => a.inner + b.inner + 1

theorem sz_nt_intro (v : ℕ) (c : NT) : sz (NT.intro v c) = sz c + 4 := by
  simp only [sz, toVal_nt_intro, Val.size]; omega

theorem sz_nt_forget (v : ℕ) (c : NT) : sz (NT.forget v c) = sz c + 4 := by
  simp only [sz, toVal_nt_forget, Val.size]; omega

theorem sz_nt_join (a b : NT) : sz (NT.join a b) = sz a + sz b + 3 := by
  simp only [sz, toVal_nt_join, Val.size]; omega

/-- **Exact cell count of a nice tree.** -/
theorem sz_nt_eq : ∀ nt : NT, sz nt = 4 * nt.inner + 1
  | .leaf => rfl
  | .intro v c => by rw [sz_nt_intro, sz_nt_eq c]; simp only [NT.inner]; omega
  | .forget v c => by rw [sz_nt_forget, sz_nt_eq c]; simp only [NT.inner]; omega
  | .join a b => by rw [sz_nt_join, sz_nt_eq a, sz_nt_eq b]; simp only [NT.inner]; omega

theorem inner_lt_size : ∀ nt : NT, nt.inner + 1 ≤ nt.size ∧ nt.size ≤ 2 * nt.inner + 1
  | .leaf => by simp [NT.inner, NT.size]
  | .intro v c => by have := inner_lt_size c; simp only [NT.inner, NT.size]; omega
  | .forget v c => by have := inner_lt_size c; simp only [NT.inner, NT.size]; omega
  | .join a b => by have := inner_lt_size a; have := inner_lt_size b; simp only [NT.inner, NT.size]; omega

/-- `sz nt + 3 ≤ 4 · size nt`. -/
theorem sz_nt_le_size (nt : NT) : sz nt + 3 ≤ 4 * nt.size := by
  have := inner_lt_size nt; rw [sz_nt_eq]; omega

/-- `2 · size nt ≤ sz nt + 1`. -/
theorem size_le_sz_nt (nt : NT) : 2 * nt.size ≤ sz nt + 1 := by
  have := inner_lt_size nt; rw [sz_nt_eq]; omega

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

theorem mx_foldr_max_le {y : List ℕ} {M : ℕ} : y.foldr max 0 ≤ M ↔ ∀ a ∈ y, a ≤ M := by
  induction y with
  | nil => simp
  | cons a y ih => simp [ih]

theorem mx_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    mx (CT.node S y ks) = max (mx S) (max (mx y) (mx ks)) := by
  simp only [mx, toVal_ct, Val.maxNat]

theorem mx_rt_node (X : Finset ℕ) (ks : List RT) : mx (RT.node X ks) = max (mx X) (mx ks) := by
  simp only [mx, toVal_rt, Val.maxNat]

/-- **`mx` of a real tree**: all its vertices are `≤ M`. -/
theorem mx_rt_le_iff (t : RT) {M : ℕ} : mx t ≤ M ↔ ∀ v ∈ t.verts, v ≤ M := by
  induction t using RT.ind with
  | h X ks ih =>
    rw [mx_rt_node, max_le_iff, mx_finset_le, mx_list_le]
    simp only [RT.verts, Finset.mem_union, RT.mem_vertsL_iff]
    constructor
    · rintro ⟨h1, h2⟩ v (hv | ⟨k, hk, hv⟩)
      · exact h1 v hv
      · exact (ih k hk).1 (h2 k hk) v hv
    · intro h
      exact ⟨fun v hv => h v (Or.inl hv), fun k hk => (ih k hk).2 fun v hv => h v (Or.inr ⟨k, hk, hv⟩)⟩

/-- The vertices named by `intro`/`forget` constructors of a nice tree. -/
def _root_.Lax689794Proofs.Trees.NT.mentioned : NT → Finset ℕ
  | .leaf => ∅
  | .intro v c => insert v c.mentioned
  | .forget v c => insert v c.mentioned
  | .join a b => a.mentioned ∪ b.mentioned

/-- Every natural in the view of `nt` is `≤ M` once `3 ≤ M` (constructor tags) and every mentioned vertex is. -/
theorem mx_nt_le {M : ℕ} (h3 : 3 ≤ M) (nt : NT) (h : ∀ v ∈ nt.mentioned, v ≤ M) : mx nt ≤ M := by
  induction nt with
  | leaf => simp [mx, Val.maxNat]
  | intro v c ih =>
    have hc := ih (fun u hu => h u (by simp [NT.mentioned, hu]))
    have hv := h v (by simp [NT.mentioned])
    simp only [mx, toVal_nt_intro, Val.maxNat] at hc ⊢
    omega
  | forget v c ih =>
    have hc := ih (fun u hu => h u (by simp [NT.mentioned, hu]))
    have hv := h v (by simp [NT.mentioned])
    simp only [mx, toVal_nt_forget, Val.maxNat] at hc ⊢
    omega
  | join a b iha ihb =>
    have ha := iha (fun u hu => h u (by simp [NT.mentioned, hu]))
    have hb := ihb (fun u hu => h u (by simp [NT.mentioned, hu]))
    simp only [mx, toVal_nt_join, Val.maxNat] at ha hb ⊢
    omega

theorem le_mx_nt : ∀ (nt : NT) {v : ℕ}, v ∈ nt.mentioned → v ≤ mx nt
  | .leaf, v, h => by simp [NT.mentioned] at h
  | .intro w c, v, h => by
    simp only [NT.mentioned, Finset.mem_insert] at h
    simp only [mx, toVal_nt_intro, Val.maxNat]
    rcases h with rfl | h
    · omega
    · have := le_mx_nt c h; simp only [mx] at this; omega
  | .forget w c, v, h => by
    simp only [NT.mentioned, Finset.mem_insert] at h
    simp only [mx, toVal_nt_forget, Val.maxNat]
    rcases h with rfl | h
    · omega
    · have := le_mx_nt c h; simp only [mx] at this; omega
  | .join a b, v, h => by
    simp only [NT.mentioned, Finset.mem_union] at h
    simp only [mx, toVal_nt_join, Val.maxNat]
    rcases h with h | h
    · have := le_mx_nt a h; simp only [mx] at this; omega
    · have := le_mx_nt b h; simp only [mx] at this; omega

theorem mentioned_subset_under_of_wf : ∀ nt : NT, nt.Wf → nt.mentioned ⊆ nt.under
  | .leaf, _ => by simp [NT.mentioned]
  | .intro v c, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (mentioned_subset_under_of_wf c h.2 hx)
  | .forget v c, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_insert] at hx
    simp only [NT.under]
    rcases hx with rfl | hx
    · exact NT.bag_subset_under c h.1
    · exact mentioned_subset_under_of_wf c h.2 hx
  | .join a b, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_union] at hx
    simp only [NT.under, Finset.mem_union]
    rcases hx with hx | hx
    · exact Or.inl (mentioned_subset_under_of_wf a h.2.1 hx)
    · exact Or.inr (mentioned_subset_under_of_wf b h.2.2 hx)

theorem under_subset_mentioned : ∀ nt : NT, nt.under ⊆ nt.mentioned
  | .leaf => by simp [NT.under]
  | .intro v c => by
    intro x hx
    simp only [NT.under, Finset.mem_insert] at hx
    simp only [NT.mentioned, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (under_subset_mentioned c hx)
  | .forget v c => by
    intro x hx
    simp only [NT.under] at hx
    simp only [NT.mentioned, Finset.mem_insert]
    exact Or.inr (under_subset_mentioned c hx)
  | .join a b => by
    intro x hx
    simp only [NT.under, Finset.mem_union] at hx
    simp only [NT.mentioned, Finset.mem_union]
    rcases hx with hx | hx
    · exact Or.inl (under_subset_mentioned a hx)
    · exact Or.inr (under_subset_mentioned b hx)

/-- For a shape-correct nice tree: every natural in its view is `≤ M` once `3 ≤ M` and the vertices are. -/
theorem mx_nt_le_of_wf {nt : NT} (h : nt.Wf) {M : ℕ} (h3 : 3 ≤ M) (hv : ∀ v ∈ nt.under, v ≤ M) : mx nt ≤ M :=
  mx_nt_le h3 nt fun v hx => hv v (mentioned_subset_under_of_wf nt h hx)

theorem under_le_mx_nt (nt : NT) {v : ℕ} (hv : v ∈ nt.under) : v ≤ mx nt :=
  le_mx_nt nt (under_subset_mentioned nt hv)

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E2
section SourceModule68

/-! ### `Lax689794Proofs.Fun.E2Defs` -/

section

/-!
# E2: the table `e2Tbl` (ids `160 … 255`) — `norm`, `forgetC`, `joinC`, `domCB` as F-functions

Ids:

| id | function | arguments |
|---|---|---|
| 160 `fVerts` | `CT.verts` | `[c]` |
| 161 `fVertsL` | `CT.vertsL` | `[ks]` |
| 162 `fKeyLe` | `decide (key S a ≤ key S b)` | `[S, a, b]` |
| 163 `fSortKids` | `CT.sortKids` | `[S, ks]` |
| 164 `fKeep` | `CT.keep` | `[S, k]` |
| 165 `fNormNode` | `CT.normF`-shaped `normNode` on the *filtered/normalised* kids | `[S, y, ks]` |
| 166 `fNorm` | `CT.norm` | `[c]` |
| 167 `fNormC` | `norm` with a dummy context (calling convention of `map`) | `[ctx, c]` |
| 168 `fRelE` | `CT.relabel (·.erase x)` (also usable as a `map` callee) | `[x, c]` |
| 169 `fForgetC` | `CT.forgetC` | `[x, c]` |
| 170 `fSubC` | `e - c` (`map` callee) | `[c, e]` |
| 171 `fSubMap` | `d.map (· - c)` (`map` callee) | `[c, d]` |
| 172 `fLeK` | `decide (e ≤ kmax)` | `[kmax, e]` |
| 173 `fAllLe` | `d.all (· ≤ kmax)` | `[kmax, d]` |
| 174 `fJoinYs` | the list `ys` of `joinC` | `[S, kmax, y, y']` |
| 175 `fMkNode` | `node S d kk` (`map` callee, context `(S, kk)`) | `[(S, kk), d]` |
| 176 `fMapKK` | `ys.map (node S · kk)` (`flatMap` callee, context `(S, ys)`) | `[(S, ys), kk]` |
| 177 `fJoinC` | `CT.joinC` | `[kmax, a, b]` |
| 178 `fJoinKids` | `CT.joinKids` | `[kmax, ks, ks']` |
| 179 `fConsTo` | `c :: l` | `[c, l]` |
| 180 `fConsAll` | `rest.map (c :: ·)` (`flatMap` callee, context `rest`) | `[rest, c]` |
| 181 `fDomC` | `CT.domCB` | `[a, b]` |
| 182 `fDomCL` | `CT.domCBL` | `[ks, ks']` |

The function `ringTypList` (E1) is called through an id `rid` that the assembler chooses (`e2Tbl rid`).
-/

namespace Lax689794Proofs.Fun

namespace E2

open Lib1

theorem e2Tbl_lt (rid : ℕ) {f : ℕ} {b : Tm} (h : e2Tbl rid f = some b) : 160 ≤ f ∧ f < 183 := by
  unfold e2Tbl at h
  split at h <;> first | (simp at h; done) | omega

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Base` -/

/-!
# arithmetic of tree recursions, size lemmas, `verts`, `keyLe`, `sortKids`

* `wt c = 2·count c - 1`; `tree_step` : the potential argument that turns a per-node cost `C·(m+1)·s^e`
  (`m` = number of kids) into the whole-tree bound `C·wt c·s^e ≤ 2C·count·s^e`;
* `card_verts_le : |verts c| ≤ sz c`, `sz_relE_le`, `sz_norm_le`;
* `verts_runs`, `keyLe_runs`, `sortKids_runs`.
-/

/-! ## potentials -/

/-! ## sizes -/

/-! ## `Ext` plumbing -/

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

/-! ### `Lax689794Proofs.Fun.E2Sz` -/

/-!
# sizes never grow under `norm`, `relabel (erase ·)`, `filter`, `sort`, `typical`

`sz_norm_le : sz (norm c) ≤ sz c` and the same for `forgetC`.  These make the cost of `norm` and `forgetC` bounds in terms of
the *input* size only.
-/

/-! ### `Lax689794Proofs.Fun.E2Norm` -/

/-!
# `keep`, `normNode`, `norm` as F-functions

* `keep_runs`, `normNode_runs` (cost `3000 (m+1) (s+1)^4`, `m` = number of kids);
* `norm_runs_aux` : `Runs fNorm [toVal c] (toVal (norm c)) (3100 · wt c · (sz c + 1)^4)`, `wt c = 2 count c - 1`
  (the per-node local cost is charged through the potential `tree_step` of `E2Base`);
* `norm_runs` : cost `6200 (s + 1)^5` for `sz c ≤ s`, hypothesis `14000 (s+1)^5 < B`.
-/

/-! ### `Lax689794Proofs.Fun.E2Forget` -/

/-!
# `forgetC` as an F-function

`relE x c = relabel (·.erase x) c` (id 168, also the `map` callee of its own recursion) and `forgetC x c = norm (relE x c)`.
Cost `≤ 7000 (s + 1)^5` for `sz c ≤ s`.
-/

/-! ### `Lax689794Proofs.Fun.E2Join1` -/

/-!
# `joinC`, part 1 — Lean-level facts and the helpers (`subMap`, `allLe`, `joinYs`, `mapKK`, `consAll`)

Notation: `xb nb k = cbound nb k 1 = 2^(4(nb+k+2))` (so `cbound nb k m = (xb nb k)^m`);  `4^(2k+1) ≤ xb`, `k+1 ≤ xb`, `256 ≤ xb`.
-/

/-! ## Lean-level facts -/

/-! ## `Runs` helpers -/

/-! ### `Lax689794Proofs.Fun.E2Join2` -/

/-!
# `joinC` and `joinKids` as F-functions

Cost of `joinC kmax a b` for `Good B0 a`, `Good B0 b`, entries `≤ kmax`, `sz ≤ s`:

    Hb X R0 s a = 8000 (s+1) (X^3)^(count a) + count a · R0,     X = cbound |B0| kmax 1 = 2^(4(|B0|+kmax+2)),

where `R0` bounds the cost of one call of `ringTypList` on entries `≤ kmax` and length `≤ 2 kmax + 1`.
-/

/-! ### `Lax689794Proofs.Fun.E2Dom` -/

/-!
# `domCB` as an F-function (used by `realIntro` / `realJoin`)

`domCB a b` (`DomC`-decision).  Cost `C · wt a` with `C = 60·3^(2L) + 60 s + 300` when every run sequence of `a`, `b` has length `≤ L`
(`CT.RB s L`) and `sz ≤ s`; the exponential factor is `E1A.domB`'s (`60·3^(|y|+|y'|)`, as the Lean recursion).
-/

/-! ### `Lax689794Proofs.Fun.E2` -/

section

/-!
# E2: the assembled interface — table `e2Tbl` (ids 160…182), concrete cost bounds with the E1 functions

`e2Tbl rid` (E2Defs) has the E2 functions; `rid` is the id of `ringTypList` in the assembled table.  With E1's table
(`E1.e1Tbl`, ids `128 … 157`, `ringTypList` at `E1C.fRingTypList = 152`) the combined table is `e12Tbl`.

**How the assembler uses this.**  Every theorem below is stated for an arbitrary table `Δ'` with `hΔ : e2Δ 152 ⊑ Δ'` and
`hE1 : E1.e1Δ ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ (e2Tbl 152) e3Tbl))`, obtain both by
`Ext.layer_mono (Ext.orElse_left …)` / `Ext.layer_mono (Ext.orElse_right (disj) …)`; `e2Tbl_disj_e1` is the disjointness fact).
The ids are `E2.fNorm = 166`, `E2.fForgetC = 169`, `E2.fJoinC = 177`, `E2.fJoinKids = 178`, `E2.fDomC = 181`, `E2.fKeyLe`, `E2.fSortKids`, `E2.fVerts`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `CT.norm` | `fNorm` | `[c]` | `norm_runs_e12` | `6200 (s+1)^5`, `sz c ≤ s` |
| `CT.forgetC` | `fForgetC` | `[x, c]` | `forgetC_runs_e12` | `7000 (s+1)^5` |
| `CT.joinC` | `fJoinC` | `[kmax, a, b]` | `joinC_runs_e12` | `14000 (s+1) 2^(48 (|B|+kmax+2)^3)` for `Wf B kmax a, b`, `sz ≤ s` |
| `CT.domCB` | `fDomC` | `[a, b]` | `domC_runs_e12` | `(30 s + 60·3^(2L) + 100)·2 count a`, run sequences `≤ L` |
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

/-- the E2 table is disjoint from the E1 table -/
theorem e2Tbl_disj_e1 (rid : ℕ) : ∀ f b, e2Tbl rid f = some b → E1.e1Tbl f = none := by
  intro f b h
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  have h1 := E1.e1Tbl_lt hc
  have h2 := (e2Tbl_lt rid h).1
  omega

/-! ## the interface with `ringTypList` -/

/-! ## the pure-arithmetic bound on the `ringTypList` contribution -/

/-! ## the concrete statements -/

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

end E2

end Lax689794Proofs.Fun

end

end SourceModule68

-- Lax689794Proofs.Fun.E3
section SourceModule69

/-! ### `Lax689794Proofs.Fun.E3DefsA` -/

section

/-!
# E3 (layer A): helpers, `winPlans`, `kidChoices` — the terms (ids `256 …`)

| id | function | arguments |
|---|---|---|
| 256 `fPlus1` | `plus1 y` | `[y]` |
| 257 `fRangeP` | `List.range' lo n` | `[lo, n]` |
| 258 `fEnds1` | the first-type end plans of `winPlans` (`map` callee) | `[(v,lo,t), f]` |
| 259 `fEnds2` | the second-type end plans | `[(v,lo,t), f]` |
| 260 `fFstF` | `x.1` (`map` callee) | `[_, x]` |
| 261 `fSndFstF` | `x.2.1` | `[_, x]` |
| 262 `fUnionStep` | `acc ∪ x.2.2` (`foldl` callee) | `[_, acc, x]` |
| 263 `fWhole` | the whole-plans of `winPlans` (`map` callee) | `[(v,lo,t), combo]` |
| 264 `fWinPlans` | `CT.winPlans` | `[v, lo, t]` |
| 265 `fSomeF` | `(some p.1, p.2.1, p.2.2)` | `[_, p]` |
| 266 `fConsF` | `o :: x` (`map` callee, context `o`) | `[o, x]` |
| 267 `fKcLam` | `(kidChoices v ks).map (o :: ·)` (`flatMap` callee, context = that list) | `[kc, o]` |
| 268 `fKidChoices` | `CT.kidChoices` | `[v, ks]` |
-/

namespace Lax689794Proofs.Fun

namespace E3A

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 256 ≤ f ∧ f < 269 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsB` -/

section

/-!
# E3 (layer B): `wtopPlans`, `allChains`, `attachPlans` — the terms (ids `288 …`)

| id | function | arguments |
|---|---|---|
| 288 `fTopDirect` | `(top none p.1, p.2.1, p.2.2)` (`map` callee) | `[_, p]` |
| 289 `fPre1In` | first-type pre-cut result (`map` callee, context `(f, v, t)`) | `[(f,v,t), p]` |
| 290 `fPre1` | `f ↦ (winPlans v f t).map …` (`flatMap` callee, context `(v, t)`) | `[(v,t), f]` |
| 291 `fPre2In` | second-type pre-cut result | `[(f,v,t), p]` |
| 292 `fPre2` | `f ↦ (winPlans v (f+1) t).map …` | `[(v,t), f]` |
| 293 `fWtopPlans` | `CT.wtopPlans` | `[v, t]` |
| 294 `fCandFn` | `c ↦ N ∪ c.toFinset` (context `N`) | `[N, c]` |
| 295 `fChainCands` | `CT.chainCands` | `[S, N]` |
| 296 `fPairCh` | `M ↦ (chain, M)` (context `chain`) | `[chain, M]` |
| 297 `fSubOf` | `X ↦ decide (X ⊆ bound)` (context `bound`) | `[bound, X]` |
| 298 `fSel` | `X ↦ X ⊆ bound && (chain.isEmpty || X ⊂ bound)` (context `(bound, chain)`) | `[(bound,chain), X]` |
| 299 `fGoStep` | `X ↦ chainsGo cands fuel X (chain ++ [X])` (context `(cands, fuel, chain)`) | `[ctx, X]` |
| 300 `fChainsGo` | `CT.chainsGo` | `[cands, fuel, bound, chain]` |
| 301 `fAllChains` | `CT.allChains` | `[S, N]` |
| 302 `fPathStep` | `node X [X.card] [acc]` (`foldr` callee) | `[_, X, acc]` |
| 303 `fPathSubtree` | `CT.pathSubtree` | `[v, chain, M]` |
| 304 `fAttIn1` | first-type cut result of `attachPlans` (context `(br, cm, t)`) | `[ctx, f]` |
| 305 `fAttIn2` | second-type cut result | `[ctx, f]` |
| 306 `fAtt` | `cm ↦ …` (`flatMap` callee, context `(v, t)`) | `[(v,t), cm]` |
| 307 `fAttachPlans` | `CT.attachPlans` | `[v, N, t]` |
-/

namespace Lax689794Proofs.Fun

namespace E3B

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 288 ≤ f ∧ f < 308 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsC` -/

section

/-!
# E3 (layer C): `introKids`, `introPlans`, `maxEntry`, `introC` — the terms (ids `320 …`)

| id | function | arguments |
|---|---|---|
| 320 `fSubN` | `p ↦ decide (N ⊆ p.2.2)` (`filter` callee, context `N`) | `[N, p]` |
| 321 `fMk1` | `p ↦ ([], p.1, p.2.1)` (`map` callee) | `[_, p]` |
| 322 `fMk2` | `p ↦ ([], p.1, p.2)` (`map` callee) | `[_, p]` |
| 323 `fKid` | `r ↦ (pre.length :: r.1, r.2.1, node S y (pre ++ r.2.2 :: post))` (context `(pre.length, S, y, pre, post)`) | `[ctx, r]` |
| 324 `fIntroKids` | `CT.introKids` | `[v, N, S, y, pre, ks]` |
| 325 `fIntroPlans` | `CT.introPlans` | `[v, N, t]` |
| 326 `fMaxL` | `l.foldr max 0` | `[l]` |
| 327 `fMaxEntryL` | `CT.maxEntryL` | `[ks]` |
| 328 `fMaxEntry` | `CT.maxEntry` | `[c]` |
| 329 `fNormOf` | `r ↦ norm r.2.2` (`map` callee; calls the id `fNormId = 166` of `E2`) | `[_, r]` |
| 330 `fLeKC` | `c ↦ decide (c.maxEntry ≤ kmax)` (`filter` callee, context `kmax`) | `[kmax, c]` |
| 331 `fIntroC` | `CT.introC` | `[kmax, v, N, t]` |
| 332 `fIntroCUn` | `CT.introC` on the packed argument `(kmax, v, N, t)` | `[p]` |

The id of `CT.norm` in the table of E2 is `fNormId = 166` (`E2.fNorm`).
-/

namespace Lax689794Proofs.Fun

namespace E3C

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 320 ≤ f ∧ f < 333 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3Util` -/

/-!
# E3: small utilities (size / `mx` facts about the data the enumerations manipulate)
-/

/-! ### `Lax689794Proofs.Fun.E3MathA` -/

/-!
# E3: facts about `winPlans` / `kidChoices` used by the cost analysis

* every vertex set in the output is contained in `verts` of the input (so its cardinality is `≤ sz`);
* `card_verts_le_sz`;
* every combination has one entry per kid, and `kidChoices` is never empty;
* the `whole` part of `winPlans` is at least as long as `kidChoices`.
-/

/-! ### `Lax689794Proofs.Fun.E3A1` -/

/-! ### `Lax689794Proofs.Fun.E3A2` -/

/-! ### `Lax689794Proofs.Fun.E3B1` -/

/-! ### `Lax689794Proofs.Fun.E3B2` -/

/-! ### `Lax689794Proofs.Fun.E3MathC` -/

/-!
# E3: facts about `wtopPlans` used by the cost analysis of `introPlans`
-/

/-! ### `Lax689794Proofs.Fun.E3C1` -/

/-! ### `maxEntry` -/

/-! ### `Lax689794Proofs.Fun.E3C2` -/

/-! ### `Lax689794Proofs.Fun.E3C3` -/

/-! ### `Lax689794Proofs.Fun.E3D` -/

/-!
# E3 (assembly, part 1): discharging the length hypotheses of `introPlans_runs` with the bounds of P1

For a well-formed characteristic `t` (`Wf Bs kmax t`), with `b = |Bs|` and `M = runBound b`:

* `AM = (4·kmax+3)·(4·kmax+4)^(2M) + (2^b+1)^(b+2)·(4·kmax+3)`,
* `G = M·AM + 1`, `Ω = 2^b + 1`,

and every sub-run-tree `ν` (`Good Bs ν`, `maxEntry ν ≤ kmax`, `count ν ≤ M`) satisfies the hypotheses `hG`, `hΩ` of
`introPlans_runs` (`wtopPlans`, `allChains`, `attachPlans`, `introPlans` have fewer than `G` elements,
`chainCands` fewer than `Ω`).
-/

/-! ### `Lax689794Proofs.Fun.E3Arith` -/

/-!
# E3 (assembly, part 2): the pure arithmetic of the final cost bound
-/

/-! ### `Lax689794Proofs.Fun.E3Final` -/

/-!
# E3 (assembly, part 3): the `Runs` theorem for `CT.introC` with the closed-form cost

`introCCost W s = 10^16 · W^15 · 2^(128 s³)` with `W = U + 1` (`U ≥` all sizes and naturals of the input) and
`s = |B| + kmax + 2`: polynomial in the size times `2^{O((|B|+kmax+2)^3)}`.
-/

/-! ### `Lax689794Proofs.Fun.E3` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

/-!
# E3: the assembled interface — table `e3Tbl` (ids `256 … 332`), `Runs` / `Embeds` for `CT.introC`

The table is `e3Tbl = orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)`; `E3C.Δ` is the layered table used in the proofs and
`ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl`.  **How the assembler uses this.**  Let `Δ'` be a table with
`hΔ : layerΔ Lib.Δ 128 e3Tbl ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ e2Tbl e3Tbl))` obtain `hΔ` by
`Ext.layer_mono (Ext.orElse_right …)` from the disjointness fact `e3Tbl_lt : e3Tbl f = some _ → 256 ≤ f ∧ f < 333`);
then `Ext.trans ext_e3 hΔ : E3C.Δ ⊑ Δ'` is the hypothesis of every theorem of the `E3A/E3B/E3C` layers.
The function `norm` is *not* part of this table: its id is `E3C.fNormId = 166` (= `E2.fNorm`); the theorems take its
behaviour as a hypothesis (`hnorm`), discharged by `E2.norm_runs_e12` (cost `6200 (s+1)^5`), and `hnsz` by `E2.sz_norm_le`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `plus1`, `List.range'` | 256, 257 | `[y]`, `[lo, n]` | `E3A.plus1_runs`, `rangeP_runs` | `12|y|+6`, `14 n+6` |
| `CT.winPlans` | 264 | `[v, lo, t]` | `E3A.winPlans_runs` | `Q (3 count t - 1) (|out|+1)`, `Q ≥ 1000 (U+1)^2` (output-sensitive) |
| `CT.kidChoices` | 268 | `[v, ks]` | `E3A.kidChoices_runs` | `Q (3 countL ks + 1) (|out|+1)` |
| `CT.wtopPlans` | 293 | `[v, t]` | `E3B.wtopPlans_runs` | `100 P (|out|+1)`, `P ≥ Q (3 count t - 1)` |
| `CT.chainCands` | 295 | `[S, N]` | `E3B.chainCands_runs` | `500 (U+1)^2 · 2^{|S \ N|}` |
| `CT.chainsGo` | 300 | `[cands, fuel, bound, chain]` | `E3B.chainsGo_runs` | `Qc (fuel+1)(2|out|+1)`, `Qc ≥ 1000 (U+1)(|cands|+1)` |
| `CT.allChains` | 301 | `[S, N]` | `E3B.allChains_runs` | `Qc (U+1)(2|out|+2)` |
| `CT.pathSubtree` | 303 | `[v, chain, M]` | `E3B.pathSubtree_runs` | `300 (U+1)^2` |
| `CT.attachPlans` | 307 | `[v, N, t]` | `E3B.attachPlans_runs` | `2 Qc (U+1) (2|allChains|+2)` |
| `CT.introKids` | 324 | `[v, N, S, y, pre, ks]` | `E3C.introKids_runs` | `Q₀ (3 countL ks + 1)` |
| `CT.introPlans` | 325 | `[v, N, t]` | `E3C.introPlans_runs` | `Q₀ (3 count t - 1)` |
| `CT.maxEntry` | 328 | `[c]` | `E3C.maxEntry_runs` | `40 sz c` |
| `CT.introC` | 331 | `[kmax, v, N, t]` | `E3C.introC_runs`, **`E3C.introC_runs_wf`** | `introCCost (U+1) (|B|+kmax+2) = 10^16 (U+1)^15 2^{128 (|B|+kmax+2)^3}` |
| `CT.introC` (packed) | 332 | `[(kmax, v, N, t)]` | `introCUn_runs`, **`introC_embeds`** | `introCCost (sz p + mx p + 1) (|verts t|+kmax+2) + 20` |
-/

namespace Lax689794Proofs.Fun

namespace E3

open ToVal Lax689794Proofs.Chars CT

/-- the E3 table (ids `256 … 332`) -/
def e3Tbl : ℕ → Option Tm := orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)

theorem e3Tbl_lt {f : ℕ} {b : Tm} (h : e3Tbl f = some b) : 256 ≤ f ∧ f < 333 := by
  unfold e3Tbl orElseΔ at h
  rcases hA : E3A.tbl f with _ | a
  · rcases hB : E3B.tbl f with _ | b'
    · rcases hC : E3C.tbl f with _ | c
      · simp [hA, hB, hC] at h
      · have := E3C.tbl_lt hC; omega
    · have := E3B.tbl_lt hB; omega
  · have := E3A.tbl_lt hA; omega

theorem ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl := by
  intro f b h
  have hA : ∀ {c}, E3A.tbl f = some c → 256 ≤ f ∧ f < 269 := fun {c} hc => E3A.tbl_lt hc
  have hB : ∀ {c}, E3B.tbl f = some c → 288 ≤ f ∧ f < 308 := fun {c} hc => E3B.tbl_lt hc
  have hC : ∀ {c}, E3C.tbl f = some c → 320 ≤ f ∧ f < 333 := fun {c} hc => E3C.tbl_lt hc
  unfold E3C.Δ layerΔ at h
  by_cases h3 : 320 ≤ f
  · rw [if_pos h3] at h
    have hA' : E3A.tbl f = none := by
      rcases hh : E3A.tbl f with _ | c
      · rfl
      · have := hA hh; omega
    have hB' : E3B.tbl f = none := by
      rcases hh : E3B.tbl f with _ | c
      · rfl
      · have := hB hh; omega
    simp [layerΔ, e3Tbl, orElseΔ, hA', hB', h, show 128 ≤ f by omega]
  · rw [if_neg h3] at h
    unfold E3B.Δ layerΔ at h
    by_cases h2 : 288 ≤ f
    · rw [if_pos h2] at h
      have hA' : E3A.tbl f = none := by
        rcases hh : E3A.tbl f with _ | c
        · rfl
        · have := hA hh; omega
      simp [layerΔ, e3Tbl, orElseΔ, hA', h, show 128 ≤ f by omega]
    · rw [if_neg h2] at h
      unfold E3A.Δ layerΔ at h
      by_cases h1 : 128 ≤ f
      · rw [if_pos h1] at h
        simp [layerΔ, e3Tbl, orElseΔ, h, h1]
      · rw [if_neg h1] at h
        simp [layerΔ, h1, h]

/-- a table containing `e3Tbl` (ids `≥ 128`) above the library extends `E3C.Δ` -/
theorem ext_e3_of {tbl' : ℕ → Option Tm} (h : e3Tbl ⊑ tbl') : E3C.Δ ⊑ layerΔ Lib.Δ 128 tbl' :=
  Ext.trans ext_e3 (Ext.layer_mono h)

end E3

end Lax689794Proofs.Fun

end

end SourceModule69

-- Lax689794Proofs.Fun.E3Assembly
section SourceModule70

set_option linter.unusedSectionVars false

/-!
# E3: a worked assembly with E1 + E2 — `introC` is computed in the combined table

`asmTbl = e1Tbl ∪ e2Tbl ∪ e3Tbl` (ids `128 … 157`, `160 … 182`, `256 … 332`) and `asmΔ = layerΔ Lib.Δ 128 asmTbl`.
`introC_embeds_asm` is `E3.introC_embeds` with the `norm` hypotheses discharged by `E2.norm_runs_e12` / `E2.sz_norm_le`.
The final assembler adds the functions of E4–E6 to the same union.
-/

namespace Lax689794Proofs.Fun

namespace E3

open ToVal Lax689794Proofs.Chars CT

/-- the union of the E1, E2, E3 tables -/
def asmTbl : ℕ → Option Tm := orElseΔ E1.e1Tbl (orElseΔ (E2.e2Tbl E1C.fRingTypList) e3Tbl)

/-- the assembled table -/
def asmΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 asmTbl

theorem e3Tbl_disj_e2 : ∀ f b, e3Tbl f = some b → E2.e2Tbl E1C.fRingTypList f = none := by
  intro f b h
  rcases hh : E2.e2Tbl E1C.fRingTypList f with _ | c
  · rfl
  · have h1 := (E2.e2Tbl_lt _ hh).2
    have h2 := (e3Tbl_lt h).1
    omega

theorem e3Tbl_disj_e1 : ∀ f b, e3Tbl f = some b → E1.e1Tbl f = none := by
  intro f b h
  rcases hh : E1.e1Tbl f with _ | c
  · rfl
  · have h1 := E1.e1Tbl_lt hh
    have h2 := (e3Tbl_lt h).1
    omega

theorem e23_disj_e1 : ∀ f b, orElseΔ (E2.e2Tbl E1C.fRingTypList) e3Tbl f = some b → E1.e1Tbl f = none := by
  intro f b h
  unfold orElseΔ at h
  rcases hh : E2.e2Tbl E1C.fRingTypList f with _ | c
  · rw [hh] at h
    exact e3Tbl_disj_e1 f b (by simpa using h)
  · exact E2.e2Tbl_disj_e1 _ f c hh

theorem asm_ext_e3tbl : e3Tbl ⊑ asmTbl :=
  Ext.trans (Ext.orElse_right e3Tbl_disj_e2) (Ext.orElse_right e23_disj_e1)

theorem asm_ext_e3 : E3C.Δ ⊑ asmΔ := ext_e3_of asm_ext_e3tbl

theorem asm_ext_e1 : E1.e1Δ ⊑ asmΔ := Ext.layer_mono (Ext.orElse_left _ _)

theorem asm_ext_e2 : E2.e2Δ E1C.fRingTypList ⊑ asmΔ :=
  Ext.layer_mono (Ext.trans (Ext.orElse_left _ _) (Ext.orElse_right e23_disj_e1))

end E3

end Lax689794Proofs.Fun

end SourceModule70

-- Lax689794Proofs.Fun.E4Defs
section SourceModule71

/-!
# the table `e4Tbl` (ids `384 … 447`) — `nbrs`, `forgetTable`, `introTable`, `joinTable`, `tables`

`Adj` (a function) is not a value, so every function that reads adjacency takes the graph word `x : List ℕ` and reads
`adjOfWord x u v` (`= decide (u < n ∧ v < n ∧ x[1 + u n + v] = 1)`, `n = x[0]`, out of range `= 0`) with the library's `nth`.

| id | function | arguments |
|---|---|---|
| 384 `fAdjW` | `adjOfWord x u v` (a Boolean) | `[x, u, v]` |
| 385 `fNbrPred` | `w ↦ adjOfWord x v w` (`filter` callee, context `(x, v)`) | `[(x, v), w]` |
| 386 `fNbrs` | `nbrs (adjOfWord x) v B` | `[x, v, B]` |
| 387 `fNtBag` | `NT.bag nt` | `[nt]` |
| 388 `fForgetTable` | `forgetTable x T` | `[x, T]` |
| 389 `fIntroCb` | `t ↦ introC kmax v N t` (`flatMap` callee, context `(kmax, v, N)`) | `[(kmax, v, N), t]` |
| 390 `fIntroTable` | `introTable kmax v N T` | `[kmax, v, N, T]` |
| 391 `fJoinInner` | `cb ↦ joinC kmax ca cb` (context `(kmax, ca)`) | `[(kmax, ca), cb]` |
| 392 `fJoinOuter` | `ca ↦ Tb.flatMap (joinC kmax ca ·)` (context `(kmax, Tb)`) | `[(kmax, Tb), ca]` |
| 393 `fJoinTable` | `joinTable kmax Ta Tb` | `[kmax, Ta, Tb]` |
| 394 `fTables` | `tables (adjOfWord x) k nt` | `[x, k, nt]` |
| 395 `fTablesUn` | the same on the packed argument `(x, k, nt)` | `[p]` |
| 396 `fTablesFirst` | `(tables (adjOfWord x) k nt).head?` | `[x, k, nt]` |

`forgetTable`, `introTable`, `joinTable` are exactly the Lean definitions (`dedup` of a `map` / `flatMap`), so the
value of a run is *literally* the Lean function; only the cost needs the size bounds of P1.
-/

namespace Lax689794Proofs.Fun

namespace E4

open Lib1

theorem e4Tbl_lt {f : ℕ} {b : Tm} (h : e4Tbl f = some b) : 384 ≤ f ∧ f < 448 := by
  unfold e4Tbl at h
  split at h <;> first | (simp at h; done) | omega

theorem ext_lib : Lib.Δ ⊑ e4Δ := Ext.layer e4Tbl (fun _ _ h => Lib.Δ_lt h)

namespace Ext4

variable {Δ' : ℕ → Option Tm} (h : Ext4 Δ')

include h

theorem lib : Lib.Δ ⊑ Δ' := Ext.trans ext_lib h.e4

theorem l1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 h.lib

end Ext4

end E4

end Lax689794Proofs.Fun

end SourceModule71

-- Lax689794Proofs.Fun.E4Base
section SourceModule72

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees

section base

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

/-- `nth` with a default: out of range it is `0`. -/
theorem nth0_runs (xs : List ℕ) (i : ℕ) (hB : 1 < B) :
    Runs Δ' B fNth [toVal xs, toVal i] (toVal (xs.getD i 0)) (14 * xs.length + 9) := by
  induction xs generalizing i with
  | nil =>
    refine Runs.mk (hΔ.l1 _ _ Δ_nth) ?_
    simp only [List.getD_nil, toVal_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ.l1 _ _ Δ_nth) ?_
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.fst; apply EvLe.var; rfl)
      · simp
    | succ i =>
      have ih := ih i
      simp only [List.getD_cons_succ]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs1034_15 ?hrun1034_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

/-! ### the bag of a nice tree -/

end base

end E4

end Lax689794Proofs.Fun

end SourceModule72

-- Lax689794Proofs.Fun.E5Inst
section SourceModule73

/-! ### `Lax689794Proofs.Fun.E5Util` -/

/-!
# generic arithmetic and size lemmas used by the E5 layers

* sums of per-element costs (`sum_map_le_mul`, `sum_map_const`);
* `sz` of `take / drop / filter / map / append / perm` of lists;
* powers `t ^ d` of `t = s + 1` as atoms (`pw_le`).
-/

/-! ## sums -/

/-! ## powers of `t = s + 1` -/

/-! ## sizes of list operations -/

/-! ## `typical` does not lengthen -/

/-! ## reaching the library / E1 from an extension of `e1Δ` -/

/-! ### `Lax689794Proofs.Fun.E5Ext` -/

/-!
# the external functions E5 calls, as hypotheses

`E5` embeds `analyze … realJoin`; these call functions owned by other work packages:

| function | owner | id | shape of the hypothesis |
|---|---|---|---|
| `CT.norm` | E2 | `166` (`E5.idNorm`) | `Ext5.norm` : `Runs` for `sz c ≤ s`, cost `cNorm s`, plus `sz (norm c) ≤ sz c` |
| `decide (CT.key S a ≤ CT.key S b)` | E2 | `162` (`E5.idKeyLe`) | `Ext5.keyLe` |
| `CT.domCB` | E2 | `181` (`E5.idDomC`) | `Ext5.domC` (precondition `Ext5.PD`) |
| `CT.joinC` | E2 | `177` (`E5.idJoinC`) | `ExtJ` (precondition `PJ`, cost `cJ`) |
| `CT.introPlans` | E3 | passed at run time (first argument of `realIntro`) | `ExtIP` (precondition `PIP`, cost `cIP`) |

The E2 ids are those of the docstring table of `Fun/E2Defs.lean` (contract: the assembler must use them, or re-point
`E5.idNorm …`).  Every hypothesis has the same shape as the corresponding `E2`/`E3` theorem
(`E2.norm_runs`, `E2.keyLe_runs`, …): *for every `B` above the cost, the function runs within the cost*.  The cost functions
are abstract (`ℕ → ℕ` in the size bound `s`), so nothing here depends on the constants of E2/E3.
-/

/-! ### `Lax689794Proofs.Fun.E5A` -/

section

/-!
# E5 (layer A): small helpers, `AR.char`, `AR.toRT`, `RT.prof`, `RT.char`

Ids `448 …`:

| id | function | arguments |
|---|---|---|
| 448 `fNthD` | `List.getD` | `[xs, i, d]` |
| 449 `fCards` | `ns.map (·.bag.card)` | `[ns]` |
| 450 `fCharAR` | `AR.char` | `[r]` |
| 451 `fCharARL` | `AR.charL` | `[ks]` |
| 452 `fChainToRT` | `AR.chainToRT` | `[ns, ks]` |
| 453 `fToRT` | `AR.toRT` | `[r]` |
| 454 `fToRTL` | `AR.toRTL` | `[ks]` |
| 455 `fProf` | `RT.prof B t` | `[B, t]` |
| 456 `fProfL` | `RT.profL B ks` | `[B, ks]` |
| 457 `fChar` | `RT.char B t` (calls `norm`, id `E5.idNorm`) | `[B, t]` |

Cost shape: every function has cost `κ · (#nodes) · (s+1)^d` where `s` bounds the sizes of the arguments.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5A

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5

/-! ## the terms -/

abbrev size : ℕ := 458

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 458 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h448 : 448 ≤ f := by omega
    simp only [h448, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

/-! ## counting runs of an analysis -/

/-! ## the lemmas -/

end E5A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5B` -/

/-!
# E5 (layer B): `sortAR`, `analyzeNode`, `analyze`

Ids `460 …`:

| id | function | arguments |
|---|---|---|
| 460 `fKeyLeAR` | `decide (key S a.char ≤ key S b.char)` (comparison of `sortAR`) | `[S, a, b]` |
| 461 `fSortAR` | `sortAR` | `[S, ks]` |
| 462 `fPruned` | the predicate `p.2.isLeaf && decide (p.2.S ⊆ S)` | `[S, p]` |
| 463 `fNotPruned` | its negation | `[S, p]` |
| 464 `fFstP` / 465 `fSndP` | `p.1` / `p.2` (`map` callees) | `[_, p]` |
| 466 `fAnalyzeNode` | `analyzeNode` | `[Bd, X, kids]` |
| 467 `fAnalyze` | `analyze` | `[Bd, t]` |
| 468 `fAnalyzeL` | `analyzeL` | `[Bd, ks]` |

The recursion of `analyze` is charged per node: `Runs … fAnalyze … (cA E s · t.size)`.
-/

/-! ## sizes -/

/-! ## the comparison and the sort -/

/-! ### `Lax689794Proofs.Fun.E5C1` -/

/-!
# E5 (layer C1): chain surgery — `dupAfter`, `cutAt`, `addV`, `addJunk`, `branchRT`

Ids `470 …`:

| id | function | arguments |
|---|---|---|
| 470 `fDupAfter` | `dupAfter` | `[i, ns]` |
| 471 `fCutAt` | `cutAt` | `[y, w, c, ns]` |
| 472 `fInRng` | `decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))` | `[s, e, i]` |
| 473 `fAddVAux` | `addV` with a running index (`addVL`) | `[v, s, e, i, ns]` |
| 474 `fAddV` | `addV` | `[v, s, e, ns]` |
| 475 `fAddJunkAux` | `addJunk` with a running index (`addJunkL`) | `[x, br, i, ns]` |
| 476 `fAddJunk` | `addJunk` | `[x, br, ns]` |
| 477 `fBranchRT` | `branchRT` | `[v, chain, M]` |
| 478 `fNxt` | `l.getD (f + 1) 0`, computed by `drop` (no arithmetic on `f`) | `[f, l]` |

The Lean `mapIdx` is replaced by the recursion with a running index (`addVL`, `addJunkL`; `addV_eq`, `addJunk_eq`).
-/

/-! ## the Lean side: `addV`, `addJunk` with a running index -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5C2` -/

/-!
# E5 (layer C2): `processRun`, `applyKids`, `applyOpt`

Ids `480 …`:

| id | function | arguments |
|---|---|---|
| 480 `fMapP1` | `Option.map (· + 1)` | `[o]` |
| 481 `fEndStep` | the `endStep` of `processRun` | `[y, wp, w, ns]` |
| 482 `fPreStep` | the `preStep` of `processRun` | `[y, wp, pre, endS]` |
| 483 `fProcessRun` | `processRun` | `[v, pre, w, r]` |
| 484 `fApplyKids` | `applyKids` | `[v, ps, ks]` |
| 485 `fApplyOpt` | `applyOpt` | `[v, p, k]` |

The Lean `let`/`match` of `processRun` is exposed as `endStepL`, `preStepL` (`processRun_eq`).
Cost: `cPR s · wn w` where `wn` counts the nodes of the region plan.
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## witnesses are small -/

/-! ## sizes of the steps -/

/-! ## region plans: size measure -/

/-! ## sizes of the results -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5C3` -/

/-!
# E5 (layer C3): `applyAt`, `applyRun`, `applyPlan`

Ids `490 …`:

| id | function | arguments |
|---|---|---|
| 490 `fAttCut` | the cut of `applyAt` for an attach plan | `[y, wp, c, ns]` |
| 491 `fApplyAt` | `applyAt` | `[v, p, r]` |
| 492 `fModifyRun` | `modifyNth (applyRun v p rest) i` | `[v, p, rest, i, ks]` |
| 493 `fApplyRun` | `applyRun` | `[v, p, path, r]` |
| 494 `fApplyPlan` | `applyPlan` | `[v, N, Bd, path, p, t]` |

`applyPlan v N Bd path p t = (applyRun v p path (analyze Bd t)).toRT`.
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5R` -/

/-!
# E5 (layer R): `realIntro`

Ids `500 …`:

| id | function | arguments |
|---|---|---|
| 500 `fEntLeY` | `decide (y.foldr max 0 ≤ kmax)` | `[kmax, y]` |
| 501 `fEntLeL` | `decide (CT.maxEntryL ks ≤ kmax)` | `[kmax, ks]` |
| 502 `fEntLe` | `decide (c.maxEntry ≤ kmax)` | `[kmax, c]` |
| 503 `fPredIntro` | the predicate of `realIntro`'s `find?` (context `(target, kmax)`) | `[ctx, r]` |
| 504 `fRealIntro` | `realIntro` (the id of `introPlans` is the first argument) | `[ip, kmax, v, N, Bd, t, target]` |
-/

/-! ## the terms -/

/-! ## `maxEntry ≤ kmax` -/

/-! ### `Lax689794Proofs.Fun.E5D` -/

/-!
# E5 (layer D): `mergeChain`, `mergeAR`, `mergeKids`, `mergeReal`, `realJoin`

Ids `520 …`:

| id | function | arguments |
|---|---|---|
| 520 `fMergeChain` | `mergeChain` | `[na, nb, prev, path]` |
| 521 `fMergeAR` | `mergeAR` | `[a, b, target]` |
| 522 `fMergeKids` | `mergeKids` | `[ka, kb, tk]` |
| 523 `fMergeReal` | `mergeReal` | `[Bd, ta, tb, target]` |
| 524 `fPredJoin` | the predicate `fun d => domCB d target` of `realJoin` (context `target`) | `[target, d]` |
| 525 `fRealJoin` | `realJoin` | `[kmax, Bd, ta, tb, target]` |
| 526 `fFlagI` / 527 `fFlagJ` | the "first visit" flags of `mergeChain` | `[prev, i]` / `[prev, j]` |

The lattice path search is E1's `findPath` (id `E1D.fFindPath = 156`).
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## size of the merged analysis -/

/-! ## chain cardinalities and the cost constants -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5W` -/

section

/-!
# E5 (layer W): tuple-argument wrappers and the `Embeds` statements

Ids `530 …` (the functions of `Embeds` take *one* argument, the tuple):

| id | wrapper of | argument tuple |
|---|---|---|
| 530 `fAnalyzeP` | `analyze` | `(Bd, t)` |
| 531 `fCutAtP` | `cutAt` | `(y, w, c, ns)` |
| 532 `fApplyPlanP` | `applyPlan` | `(v, N, Bd, path, p, t)` |
| 533 `fMergeRealP` | `mergeReal` | `(Bd, ta, tb, target)` |
| 534 `fRealIntroP` | `realIntro` | `(ip, kmax, v, N, Bd, t, target)` (`ip` = id of `introPlans`) |
| 535 `fRealJoinP` | `realJoin` | `(kmax, Bd, ta, tb, target)` |

Tuples are right-nested pairs, `(a, b, c) = (a, (b, c))`.  Every `embeds_*` theorem is stated for an arbitrary table
`Δ'` extending `E5W.Δ` (equivalently `e5Δ`, see `E5Tbl`) and the hypothesis records `Ext5` (norm, key, domC),
`ExtIP` (introPlans), `ExtJ` (joinC), which the assembler instantiates by the theorems of WPs E2/E3.
The costs are `κ · (S+1)^d`-shaped in the size `S` of the argument (and, for `realIntro`/`realJoin`, of the list of plans/join
options), plus the symbolic costs of the external functions; see the docstrings.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E5W

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-! ## the terms -/

abbrev size : ℕ := 536

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 536 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h530 : 530 ≤ f := by omega
    simp only [h530, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

/-! ## costs -/

/-! ## the `Embeds` statements -/

end E5W

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Tbl` -/

section

/-!
# E5: the table `e5Tbl` (ids `448 … 535`) and its assembly

`e5Tbl : ℕ → Option Tm` is the union of the layer tables `E5A … E5W` (disjoint ids), `e5Δ = layerΔ e1Δ 448 e5Tbl`
(the E1 functions are contained in it: E5 calls `typical`, `witnesses`, `findPath`).  `E5W.Δ = e5Δ` (`e5_eq`).

**How the assembler uses it.**  Let `T` be the assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `e1Tbl ⊑ T` and
`e5Tbl ⊑ T` then `e5Δ ⊑ layerΔ Lib.Δ 128 T` (`ext_asm`; `ext_orElse_left/right` for the two usual shapes of `T`), and every
theorem `embeds_* : … Δ' …` of `E5W`, stated for `Δ' ⊒ E5W.Δ`, applies to `Δ' := layerΔ Lib.Δ 128 T`.  External functions:
`CT.norm` (id `E5.idNorm = 166`), `decide (key S a ≤ key S b)` (`E5.idKeyLe = 162`), `CT.domCB` (`E5.idDomC = 181`),
`CT.joinC` (`E5.idJoinC = 177`) come from E2, `CT.introPlans` from E3 (its id is `ExtIP.ip`); they are hypotheses
(`Ext5`, `ExtJ`, `ExtIP` of `E5Ext`).
-/

namespace Lax689794Proofs.Fun

namespace E5Tbl

/-- the functions of E5: ids `448 … 535`. -/
def e5Tbl : ℕ → Option Tm := fun f =>
  if 530 ≤ f then E5W.tbl f else if 520 ≤ f then E5D.tbl f else if 500 ≤ f then E5R.tbl f
  else if 490 ≤ f then E5C3.tbl f else if 480 ≤ f then E5C2.tbl f else if 470 ≤ f then E5C1.tbl f
  else if 460 ≤ f then E5B.tbl f else E5A.tbl f

/-- E1's library plus the E5 functions. -/
def e5Δ : ℕ → Option Tm := layerΔ E1.e1Δ 448 e5Tbl

theorem e5_eq : E5W.Δ = e5Δ := by
  funext f
  simp only [E5W.Δ, E5D.Δ, E5R.Δ, E5C3.Δ, E5C2.Δ, E5C1.Δ, E5B.Δ, E5A.Δ, e5Δ, e5Tbl, layerΔ]
  by_cases h1 : 530 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, this]
  by_cases h2 : 520 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, this]
  by_cases h3 : 500 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, h3, this]
  by_cases h4 : 490 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, h3, h4, this]
  by_cases h5 : 480 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, h3, h4, h5, this]
  by_cases h6 : 470 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, h3, h4, h5, h6, this]
  by_cases h7 : 460 ≤ f
  · have : 448 ≤ f := by omega
    simp [h1, h2, h3, h4, h5, h6, h7, this]
  by_cases h8 : 448 ≤ f
  · simp [h1, h2, h3, h4, h5, h6, h7, h8]
  · simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- the last layer is the whole E5 table. -/
theorem ext : E5W.Δ ⊑ e5Δ := by rw [e5_eq]; exact Ext.refl _

/-- ids of the E5 table: `448 ≤ f < 536` -/
theorem e5Tbl_range {f : ℕ} {b : Tm} (h : e5Tbl f = some b) : 448 ≤ f ∧ f < 536 := by
  have h' : e5Δ f = some b := by
    unfold e5Δ layerΔ
    by_cases h448 : 448 ≤ f
    · simp [h448, h]
    · exfalso
      simp only [e5Tbl] at h
      split_ifs at h <;> first | omega | (unfold E5A.tbl at h; split at h <;> first | omega | simp at h)
  rw [← e5_eq] at h'
  have := E5W.Δ_lt h'
  refine ⟨?_, by simpa [E5W.size] using this⟩
  by_contra hf
  simp only [e5Tbl] at h
  split_ifs at h <;> first | omega | (unfold E5A.tbl at h; split at h <;> first | omega | simp at h)

theorem e5Tbl_ge {f : ℕ} {b : Tm} (h : e5Tbl f = some b) : 448 ≤ f := (e5Tbl_range h).1

theorem e5Tbl_lt {f : ℕ} {b : Tm} (h : e5Tbl f = some b) : f < 536 := (e5Tbl_range h).2

/-- **assembly**: if the assembled table `T` contains `e1Tbl` and `e5Tbl`, `e5Δ` is contained in `layerΔ Lib.Δ 128 T`. -/
theorem ext_asm (T : ℕ → Option Tm) (h1 : E1.e1Tbl ⊑ T) (h5 : e5Tbl ⊑ T) : e5Δ ⊑ layerΔ Lib.Δ 128 T := by
  intro f b h
  unfold e5Δ layerΔ at h
  by_cases h448 : 448 ≤ f
  · simp only [h448, if_true] at h
    have := h5 f b h
    have h128 : 128 ≤ f := by omega
    simp [layerΔ, h128, this]
  · simp only [h448, if_false] at h
    unfold E1.e1Δ Lib.extend layerΔ at h
    by_cases h128 : 128 ≤ f
    · simp only [h128, if_true] at h
      simp [layerΔ, h128, h1 f b h]
    · simp only [h128, if_false] at h
      simp [layerΔ, h128, h]

end E5Tbl

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Inst` -/

section

/-!
# E5: discharging the external hypotheses from the theorems of E2 and E3

`E5Ext` states what E5 needs from `norm`, `key`, `domCB`, `joinC` (E2) and `introPlans` (E3) as hypothesis records.  Here they
are *instantiated* by the proved theorems `E2.norm_runs_e12`, `E2.keyLe_runs`, `E2.domC_runs_e12`, `E2.joinC_runs_e12`,
`E3C.introPlans_runs` (with abstract costs equal to the thresholds of those theorems, so that the `Runs` facts are
`Runs.mono`-weakened).  Nothing of E5 depends on this file: it is the glue for the assembler.

* `ext5_e2 L` : `Ext5 Δ'` for every `Δ'` containing `e2Δ 152` and `e1Δ`; `Ext5.PD s a b := RB s L a ∧ RB s L b`
  (run sequences of length `≤ L`).
* `extJ_e2` : `ExtJ Δ'` (`PJ kmax a b := ∃ B0, a.Wf B0 kmax ∧ b.Wf B0 kmax`).
* `extIP_e3 …` : `ExtIP Δ'` (`ip = 325`) from `E3C.introPlans_runs`, for the parameters of that theorem.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5Inst

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5

/-! ## a worked assembly: E1 + E2 + E3 + E5 -/

theorem asmTbl_lt {f : ℕ} {b : Tm} (h : E3.asmTbl f = some b) : f < 333 := by
  unfold E3.asmTbl orElseΔ at h
  rcases h1 : E1.e1Tbl f with _ | c
  · rcases h2 : E2.e2Tbl E1C.fRingTypList f with _ | c'
    · rcases h3 : E3.e3Tbl f with _ | c''
      · simp [h1, h2, h3] at h
      · have := (E3.e3Tbl_lt h3).2; omega
    · have := (E2.e2Tbl_lt _ h2).2; omega
  · have := E1.e1Tbl_lt h1; omega

end E5Inst

end Lax689794Proofs.Fun

end

end SourceModule73

-- Lax689794Proofs.Fun.E6bRun
section SourceModule74

/-! ### `Lax689794Proofs.Fun.E4Steps` -/

/-!
# the three table steps, with abstract size parameters

`forgetTable_runs`, `introTable_runs`, `joinTable_runs`: the cost is stated in terms of bounds on the input list
(`L` = length, `s` = size of every entry) and on the intermediate list; `E4Tables` instantiates them with the P1 bounds.
-/

/-! ### `Lax689794Proofs.Fun.E4Arith` -/

/-!
# the arithmetic of the per-node cost bound

`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.  With `Y = (k+2)^3 ≥ 8` every polynomial factor `128 Y + 1`, every numeral
constant and every quantity `L = 2^(a Y)` is a power of two, so each node bound is a chain of `2^_ ≤ 2^_`.
All lemmas are stated for an abstract `Y ≥ 8` (the exponent shapes are the ones the P1 bounds have).
-/

/-! ### forget node -/

/-! ### intro node -/

/-! ### join node -/

/-! ### the same bounds in terms of the step-cost functions -/

/-! ### `Lax689794Proofs.Fun.E4Asm` -/

/-!
# E4 (3b): the three recursion steps of `fTables`, with the callee facts as hypotheses

Small contexts (no numerics), so that `ev_run` and its `simp` side goals are fast.
-/

/-! ### `Lax689794Proofs.Fun.E4Tables` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `tables` as an F-function (recursion over the nice tree), with the closed-form cost

`tables_runs`: for a good nice tree of width `≤ k + 1` whose size / labels are `≤ M`, on a graph word of length `≤ M`,
the function `fTables` computes `tables (adjOfWord x) k nt` within `nt.size · cnode M k` steps, where
`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem Y_ge (k : ℕ) : 8 ≤ (k + 2) ^ 3 := by
  have : 2 ^ 3 ≤ (k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simpa using this

/-! ### isolated numerics -/

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem size_le_M {nt : NT} {M : ℕ} (h : sz nt ≤ M) : nt.size ≤ M := by
  have := size_le_sz_nt nt; omega

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Assembly` -/

section

set_option linter.unusedSectionVars false

/-!
# E4: the worked assembly with E1 + E2 + E3 + E4 — `tables` in the union table

`asm4Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`) and
`asm4Δ = layerΔ Lib.Δ 128 asm4Tbl`.  The assembler that also adds E5/E6 takes any table `tbl'` with
`E3.asmTbl ⊑ tbl'` and `e4Tbl ⊑ tbl'` (e.g. `orElseΔ asm4Tbl e5Tbl`) and gets `Ext4 (layerΔ Lib.Δ 128 tbl')` from
`Ext4.of_tbl`; then `E_tables` (and every other E4 theorem) holds in `layerΔ Lib.Δ 128 tbl'`.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

theorem e4Tbl_disj_asm : ∀ f b, e4Tbl f = some b → E3.asmTbl f = none := by
  intro f b h
  have h4 := (e4Tbl_lt h).1
  unfold E3.asmTbl orElseΔ
  rcases h1 : E1.e1Tbl f with _ | c1
  · rcases h2 : E2.e2Tbl E1C.fRingTypList f with _ | c2
    · rcases h3 : E3.e3Tbl f with _ | c3
      · simp
      · have := (E3.e3Tbl_lt h3).2; omega
    · have := (E2.e2Tbl_lt _ h2).2; omega
  · have := E1.e1Tbl_lt h1; omega

/-- any table containing the E1–E3 union and `e4Tbl` gives the hypotheses of every E4 theorem -/
theorem Ext4.of_tbl {tbl' : ℕ → Option Tm} (ha : E3.asmTbl ⊑ tbl') (h4 : e4Tbl ⊑ tbl') :
    Ext4 (layerΔ Lib.Δ 128 tbl') :=
  ⟨Ext.trans E3.asm_ext_e1 (Ext.layer_mono ha), Ext.trans E3.asm_ext_e2 (Ext.layer_mono ha),
    Ext.trans E3.asm_ext_e3 (Ext.layer_mono ha), Ext.layer_mono h4⟩

/-- the union of E1–E4 -/
def asm4Tbl : ℕ → Option Tm := orElseΔ E3.asmTbl e4Tbl

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bFind` -/

/-!
# `findSome?` with the cost of the *examined prefix* only

`Lib4.findSome_runs` charges every element of the list.  `extract` searches the tables with `findSome?` and each
successful candidate performs a *recursive extraction*, so charging all successful candidates would multiply the
cost by the table length at every level.  Here: `prefixSome f l` is the list of examined elements (up to and including the
first `some`), and `findSome_first_runs` charges `Cn` per non-hit and `Ch` once, for the hit only.
-/

/-! ### `Lax689794Proofs.Fun.E6bDefs` -/

section

/-!
# the table `e6bTbl` (ids `704 … 767`) — `extract`

`extract adj k nt target` (`Chars/Alg.lean`) searches with `findSome?`; here it is the recursive F-function `fExtract`.

| id | function | arguments |
|---|---|---|
| 704 `fExtract` | `extract (adjOfWord x) k nt target` (an `Option RT`) | `[x, k, nt, target]` |
| 705 `fFgCand` | forget candidate `cq ↦ if forgetC y cq = target then extract c cq else none` | `[(x,k,y,c,target), cq]` |
| 706 `fInCand` | introduce candidate (`realIntro` after a successful recursive extraction) | `[((k+1,v,N),x,k,c,bag,target), cq]` |
| 707 `fJnOuter` | join outer candidate `ca ↦ Tb.findSome? (inner ca)` | `[((x,k,a,b,bag,target), Tb), ca]` |
| 708 `fJnInner` | join inner candidate | `[(ca,x,k,a,b,bag,target), cb]` |
| 709 `fExtractUn` | packed `fExtract` | `[(x, k, nt, target)]` |
| 710 `fExtractFirst` | `match tables … with [] => none | c :: _ => extract … c` (the extraction step of `improveC`) | `[x, k, nt]` |

The tables are computed once per node (`fTables`, E4); `bag`, `nbrs` once per node; the candidates run over the table.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open Lib1

theorem e6bTbl_lt {f : ℕ} {b : Tm} (h : e6bTbl f = some b) : 704 ≤ f ∧ f < 768 := by
  unfold e6bTbl at h
  split at h <;> first | (simp at h; done) | omega

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMerge` -/

/-!
# `realJoin` with the target-sequence length as a separate parameter

**Why this file exists.**  the original (unprimed, now removed) `mergeAR_runs` of `E5D` bounded the cost of one `findPath` call by `fpBound s L`, which contains
`3^(2(L+L)+1+s)`: the length `lw` of the *target run sequence* is bounded by the global size bound `s` (`findPathCost_le`,
hypothesis `lw ≤ s`).  For `realJoin` on the trees built by `extract`, `s` must dominate the size of the *real trees*, which
grows with `|nt|`, so that bound is exponential in `|nt|`.  The run sequences of a characteristic of a boundary of `b` vertices
have length `≤ 2 kmax + 1` (`RB`), a bound independent of the tree.  Here: `fpBound'` with `3^(2(L+L)+1+Ly)`, and the
three statements `mergeAR_runs'`, `mergeKids_runs'`, `mergeReal_runs'`, `realJoin_runs'` re-proved with the extra
hypothesis `RB · Ly` on the target (proofs identical to `E5D`'s; only the `findPath` cost lemma differs).
-/

/-! ### `Lax689794Proofs.Fun.E6bMath1` -/

/-!
# mathematics of the extraction cost analysis, part 1

* `char_wf` : the characteristic of a connected real tree covering the boundary is a well-formed characteristic
  (`Wf B (w+1)`) when the tree has width `w`.  (`extract` calls `realIntro`/`realJoin` on `t.char B` for the *real* trees
  it built, not on table entries, so the size bounds of the tables do not apply to them directly.)
-/

/-! ### `Lax689794Proofs.Fun.E6bMath2` -/

/-!
# mathematics of the extraction cost analysis, part 2

Run sequences of the *un-normalised* results of `introPlans` (the inputs of `norm` and `domCB` in `realIntro`) have entries
`≤ maxEntry t + 1` (a region gets the new vertex) or `≤ b + 1` (a new branch: `M ∪ {v}`), so their run sequences have length
`≤ 2 K + 1`, and the plans themselves have size polynomial in `count t` and `b`.
-/

/-! ### sizes of the plans -/

/-! ### `Lax689794Proofs.Fun.E6bZ` -/

/-!
# the `Z`-calculus

`x ≤ Z^p` bounds: monotone in `p`, closed under `*` (exponents add), `+` (exponent `+1`), `+1`, powers, and multiplication by a
numeral `c ≤ Z`.  Used to bound the polynomial cost functions of E2/E3/E5 (whose arguments are all `≤ Z^p` for the common
ceiling `Z = Zc M k`).
-/

/-! ### the cost functions of E2, E5 -/

/-! ### `Lax689794Proofs.Fun.E6bNum` -/

/-!
# the arithmetic of the cost bounds

`Yk k = (k+2)^3`, `Zc M k = (M+1) · 2^(1728 Yk k)`: a *common ceiling*.  Every quantity of the cost analysis is at most
a power of `Zc M k`: `M+1 ≤ Zc`, `2^(1728 Y) ≤ Zc`, `k+2 ≤ Y ≤ 2^Y`, constants `≤ 2^Y` (as `Y ≥ 8`).  The cost functions of
E2/E3/E5 are polynomials in the sizes, so bounding all their arguments by `Zc^a` bounds them by `C · Zc^d`.
-/

/-! ## the parameters of the `realIntro` call -/

/-! ### the basic bounds by powers of `Zc` -/

/-! ## the parameters of the `realJoin` call -/

/-! ### `Lax689794Proofs.Fun.E6bRealI` -/

/-!
# `realIntro` on the trees built by `extract`

`realIntro_at`: the F-function `E5R.fRealIntro` computes `realIntro (k+1) v N Bs t0 target` within `Zc^pRI` steps, where
`t0` is a real decomposition returned by the extraction of the child (`PTD adj c k t0`), `Bs = c.bag`.

What is used from the math layer: `PTD adj c k t0` (so `t0.char Bs` is a well-formed characteristic, `char_wf`),
`tables_wf` (the target is well formed), the P1 bounds (`Wf.vsz_le`, `introPlans_length_le`, `introPlans_vsz_le`), the
plan-size and entry bounds of `E6bMath2`, and `ir_aux` (goodness of the un-normalised results, hence of their `norm`).
-/

/-! ### numerical facts about `k` -/

/-! ### the `ExtIP` instance -/

/-! ### the main statement -/

/-! ### `Lax689794Proofs.Fun.E6bRealJ` -/

/-!
# `realJoin` on the trees built by `extract`

`realJoin_at`: `E5D.fRealJoin` computes `realJoin (k+1) a.bag ta tb target` within `Zc^pRJ` steps, where `ta`, `tb` are
real decompositions returned by the extractions of the two children (`PTD`), by `E5D.realJoin_runs'` (the version of
`E5D.realJoin_runs` with the target-sequence length `Ly` as a separate parameter, `E6bMerge`).
-/

/-! ### `Lax689794Proofs.Fun.E6bCand` -/

/-!
# the candidate functions of the searches

Each candidate function (`fFgCand`, `fInCand`, `fJnInner`) is run on one table entry.  *Miss*: the branch condition fails
(cost independent of the recursion, value `none`).  *Hit*: the condition holds; the recursive extraction(s) run (their cost is
a hypothesis) and, for introduce/join, the `realIntro`/`realJoin` call (`E6bRealI`, `E6bRealJ`).
-/

/-! ## introduce candidates -/

/-! ## join candidates (inner) -/

/-! ### `Lax689794Proofs.Fun.E6bAsm` -/

/-!
# the assembly lemmas of `fExtract` (callee facts as hypotheses, small contexts)
-/

/-! ### `Lax689794Proofs.Fun.E6bNum2` -/

/-!
# the node costs of `extract`

`Wx M k = Zc M k ^ pX` is the cost bound *per unit of `size²`*: `extract` on a nice tree with `s` nodes costs `≤ s² · Wx M k`.
The non-recursive work of a node is `≤ (its tables) + G`, with `G` from the table lengths (`Nt k = 2^(96 (k+2)^3)`),
the candidate costs (`cFgC`, `cInC`, `cJnC`) and the costs of `realIntro`/`realJoin` (`Zc^pRI`, `Zc^pRJ`).
The three numerical facts `cnode + G ≤ Wx` are the only arithmetic the induction needs.
-/

/-! ### the numerical facts -/

/-! ## the algebra of the recursion `s ↦ s²` -/

/-! ### `Lax689794Proofs.Fun.E6bMath3` -/

/-!
# the first-hit facts of the extraction (from `extract_all`, `realIntro_spec`, `realJoin_spec`)

The Lean `findSome?` stops at the first candidate for which the branch condition holds *and* the recursive extraction succeeds.
These lemmas say that the second requirement is automatic: whenever the condition holds, the candidate returns `some`.  Hence
in the cost analysis the recursive calls happen for one candidate only (per side).
-/

/-! ### `Lax689794Proofs.Fun.E6bRun` -/

/-!
# `fExtract` computes `extract` — the induction over the nice tree

`extract_runs`: for a good nice tree of width `≤ k+1` (labels and size `≤ M`, `adjOfWord x` symmetric on a set `W` containing
the vertices below `nt`), and every table entry `target`, `fExtract` computes `extract (adjOfWord x) k nt target` within
`nt.size² · Wx M k` steps.

The recursion of the Lean function: one recursive extraction per node (forget/introduce) or per side (join), *for the
first candidate whose branch condition holds*: this candidate always succeeds (`E6bMath3`), so the `findSome?` stops there.
Every other candidate costs `Cn` (condition test only).  Recurrence: `ε(s) ≤ s·cnode + G + ε(s-1)` gives `ε(s) ≤ s²·Wx`.
-/

end SourceModule74

-- Lax689794Proofs.Fun.Final
section SourceModule88

/-! ### `Lax689794Proofs.Fun.E6bFinal` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord ntOk)

/-- the closed form of the cost -/
theorem cost_closed (M k s : ℕ) : s ^ 2 * Wx M k = s ^ 2 * (M + 1) ^ 60 * 2 ^ (103680 * (k + 2) ^ 3) := by
  unfold Wx Zc Yk pX
  rw [mul_pow, ← pow_mul]
  have : 1728 * (k + 2) ^ 3 * 60 = 103680 * (k + 2) ^ 3 := by ring
  rw [this, mul_assoc]

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bAssembly` -/

section

set_option linter.unusedSectionVars false

/-!
# the worked assembly with E1 + E2 + E3 + E4 + E5 + E6b — `extract` in the union table

`asm6Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl ∪ e5Tbl ∪ e6bTbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`,
`448 … 535`, `704 … 710`), `asm6Δ = layerΔ Lib.Δ 128 asm6Tbl`.

**How the assembler references the table.**  It needs, for its own table `T` (e.g. the union that also contains E6a's
`640 … 703`), the four inclusions `E3.asmTbl ⊑ T`, `E4.e4Tbl ⊑ T`, `E5Tbl.e5Tbl ⊑ T`, `E6b.e6bTbl ⊑ T`; then
`Ext6.of_tbl … : Ext6 (layerΔ Lib.Δ 128 T)` and every theorem of `E6bFinal` (`embeds_extract`, `E_extract`,
`extractFirst_runs`) applies to `Δ' := layerΔ Lib.Δ 128 T`.  The entry points are `fExtractUn = 709` (packed argument) and
`fExtract = 704`, `fExtractFirst = 710`.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

theorem asm4Tbl_lt {f : ℕ} {b : Tm} (h : E4.asm4Tbl f = some b) : f < 448 := by
  unfold E4.asm4Tbl orElseΔ at h
  rcases h1 : E3.asmTbl f with _ | c
  · rw [h1] at h
    have := (E4.e4Tbl_lt (by simpa using h)).2; omega
  · have := E5Inst.asmTbl_lt h1; omega

theorem e5Tbl_disj_asm4 : ∀ f b, E5Tbl.e5Tbl f = some b → E4.asm4Tbl f = none := by
  intro f b h
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  have := asm4Tbl_lt hc
  have := E5Tbl.e5Tbl_ge h
  omega

/-- the union of E1–E6b -/
def asm6Tbl : ℕ → Option Tm := orElseΔ (orElseΔ E4.asm4Tbl E5Tbl.e5Tbl) e6bTbl

theorem e6bTbl_disj : ∀ f b, e6bTbl f = some b → (orElseΔ E4.asm4Tbl E5Tbl.e5Tbl) f = none := by
  intro f b h
  have h6 := (e6bTbl_lt h).1
  unfold orElseΔ
  rcases h1 : E4.asm4Tbl f with _ | c
  · rcases h2 : E5Tbl.e5Tbl f with _ | c'
    · simp
    · have := E5Tbl.e5Tbl_lt h2; omega
  · have := asm4Tbl_lt h1; omega

/-- any table containing the E1–E3 union, `e4Tbl`, `e5Tbl` and `e6bTbl` gives the hypotheses of every E6b theorem -/
theorem Ext6.of_tbl {T : ℕ → Option Tm} (ha : E3.asmTbl ⊑ T) (h4 : E4.e4Tbl ⊑ T) (h5 : E5Tbl.e5Tbl ⊑ T)
    (h6 : e6bTbl ⊑ T) : Ext6 (layerΔ Lib.Δ 128 T) :=
  ⟨E4.Ext4.of_tbl ha h4,
    Ext.trans E5Tbl.ext (E5Tbl.ext_asm T (Ext.trans (Ext.orElse_left E1.e1Tbl _ : E1.e1Tbl ⊑ E3.asmTbl) ha) h5),
    Ext.layer_mono h6⟩

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aDefs` -/

section

/-!
# the table `e6aTbl` (ids `640 … 703`) — `compress`, `niceOf`, `NT.addEverywhere`, `NT.encode` as F-functions

The functions use only the library (`Lib.Δ`); `e6aΔ = layerΔ Lib.Δ 128 e6aTbl` and every theorem is stated for an arbitrary
`Δ'` with `e6aΔ ⊑ Δ'`.

| id | function | arguments |
|---|---|---|
| 640 `fFlatKids` | `flatKids` | `[X, L]` |
| 641 `fCompress` | `compress` | `[t]` |
| 642 `fCompressC` | `compress` (`map` callee) | `[ctx, t]` |
| 643 `fBagNT` | `NT.bag` | `[nt]` |
| 644 `fIntroMany` | `introMany` | `[l, t]` |
| 645 `fForgetMany` | `forgetMany` | `[l, t]` |
| 646 `fConv` | `conv` | `[X, t]` |
| 647 `fConvNice` | `conv X (niceOf k)` (`map` callee) | `[X, k]` |
| 648 `fJoinFold` | `ts.foldl NT.join t` | `[ts, t]` |
| 649 `fNiceOf` | `niceOf` | `[t]` |
| 650 `fAddEv` | `NT.addEverywhere` | `[v, nt]` |
| 651 `fAddEvP` | `NT.addEverywhere` (tuple argument) | `[(v, nt)]` |
| 652 `fRecs` | `NT.recs` | `[b, nt]` |
| 653 `fTriple` | `[r.1, r.2.1, r.2.2]` (`flatMap` callee) | `[ctx, r]` |
| 654 `fEncode` | `NT.encode` | `[nt]` |
-/

namespace Lax689794Proofs.Fun

namespace E6a

open Lib1

abbrev fFlatKids : ℕ := 640

abbrev fCompress : ℕ := 641

abbrev fCompressC : ℕ := 642

abbrev fBagNT : ℕ := 643

abbrev fIntroMany : ℕ := 644

abbrev fForgetMany : ℕ := 645

abbrev fConv : ℕ := 646

abbrev fConvNice : ℕ := 647

abbrev fJoinFold : ℕ := 648

abbrev fNiceOf : ℕ := 649

abbrev fAddEv : ℕ := 650

abbrev fRecs : ℕ := 652

abbrev fTriple : ℕ := 653

abbrev fEncode : ℕ := 654

/-- `flatKids X L`, on `[X, L]`; a kid `node Y ls` is `cons Y ls`. -/
def flatKidsTm : Tm :=
  .ite (.isNat (V 1)) (V 1)
    (.letE (.fst (V 1))
      (.ite (.call Lib3.fSubsetS [.fst (V 0), V 1])
        (.call fAppend [.snd (V 0), .call fFlatKids [V 1, .snd (V 2)]])
        (.cons (V 0) (.call fFlatKids [V 1, .snd (V 2)]))))

def compressTm : Tm :=
  .cons (.fst (V 0)) (.call fFlatKids [.fst (V 0), .call fMap [.lit fCompressC, .lit 0, .snd (V 0)]])

def compressCTm : Tm := .call fCompress [V 1]

/-- `NT.bag`; the nice tree `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))`. -/
def bagNTTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0)
    (.ite (.eq (.fst (V 0)) (.lit 1))
      (.call Lib3.fInsertS [.fst (.snd (V 0)), .call fBagNT [.snd (.snd (V 0))]])
      (.ite (.eq (.fst (V 0)) (.lit 2))
        (.call Lib3.fEraseS [.fst (.snd (V 0)), .call fBagNT [.snd (.snd (V 0))]])
        (.call fBagNT [.fst (.snd (V 0))])))

def introManyTm : Tm :=
  .ite (.isNat (V 0)) (V 1)
    (.call fIntroMany [.snd (V 0), .cons (.lit 1) (.cons (.fst (V 0)) (V 1))])

def forgetManyTm : Tm :=
  .ite (.isNat (V 0)) (V 1)
    (.call fForgetMany [.snd (V 0), .cons (.lit 2) (.cons (.fst (V 0)) (V 1))])

/-- `conv X t = introMany (X \ bag t) (forgetMany (bag t \ X) t)`; environment `[b, X, t]` under the `let`. -/
def convTm : Tm :=
  .letE (.call fBagNT [V 1])
    (.call fIntroMany [.call Lib3.fDiffS [V 1, V 0], .call fForgetMany [.call Lib3.fDiffS [V 0, V 1], V 2]])

def convNiceTm : Tm := .call fConv [V 0, .call fNiceOf [V 1]]

def joinFoldTm : Tm :=
  .ite (.isNat (V 0)) (V 1)
    (.call fJoinFold [.snd (V 0), .cons (.lit 3) (.cons (V 1) (.fst (V 0)))])

def niceOfTm : Tm :=
  .letE (.call fMap [.lit fConvNice, .fst (V 0), .snd (V 0)])
    (.ite (.isNat (V 0)) (.call fIntroMany [.fst (V 1), .lit 0])
      (.call fJoinFold [.snd (V 0), .fst (V 0)]))

def addEvTm : Tm :=
  .ite (.isNat (V 1)) (.cons (.lit 1) (.cons (V 0) (.lit 0)))
    (.ite (.eq (.fst (V 1)) (.lit 3))
      (.cons (.lit 3) (.cons (.call fAddEv [V 0, .fst (.snd (V 1))]) (.call fAddEv [V 0, .snd (.snd (V 1))])))
      (.cons (.fst (V 1)) (.cons (.fst (.snd (V 1))) (.call fAddEv [V 0, .snd (.snd (V 1))]))))

def addEvPTm : Tm := .call fAddEv [.fst (V 0), .snd (V 0)]

/-- `NT.recs b t` (records `(kind, (vertex, other))`); for a join the second child is numbered first. -/
def recsTm : Tm :=
  .ite (.isNat (V 1)) (.cons (.cons (.lit 0) (.cons (.lit 0) (.lit 0))) (.lit 0))
    (.ite (.eq (.fst (V 1)) (.lit 3))
      (.letE (.call fRecs [V 0, .snd (.snd (V 1))])
        (.letE (.call fRecs [.add (V 1) (.call fLength [V 0]), .fst (.snd (V 2))])
          (.call fAppend [V 1, .call fAppend [V 0,
            .cons (.cons (.lit 3) (.cons (.lit 0) (.sub (.add (V 2) (.call fLength [V 1])) (.lit 1)))) (.lit 0)]])))
      (.call fAppend [.call fRecs [V 0, .snd (.snd (V 1))],
        .cons (.cons (.fst (V 1)) (.cons (.fst (.snd (V 1))) (.lit 0))) (.lit 0)]))

def tripleTm : Tm :=
  .cons (.fst (V 1)) (.cons (.fst (.snd (V 1))) (.cons (.snd (.snd (V 1))) (.lit 0)))

def encodeTm : Tm :=
  .letE (.call fRecs [.lit 0, V 0])
    (.cons (.call fLength [V 0]) (.call fFlatMap [.lit fTriple, .lit 0, V 0]))

/-- the table of E6a (ids `640 … 654`) -/
def e6aTbl : ℕ → Option Tm := fun f =>
  match f with
  | 640 => some flatKidsTm | 641 => some compressTm | 642 => some compressCTm | 643 => some bagNTTm
  | 644 => some introManyTm | 645 => some forgetManyTm | 646 => some convTm | 647 => some convNiceTm
  | 648 => some joinFoldTm | 649 => some niceOfTm | 650 => some addEvTm | 651 => some addEvPTm
  | 652 => some recsTm | 653 => some tripleTm | 654 => some encodeTm
  | _ => none

/-- the E6a layer on top of the library -/
def e6aΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 e6aTbl

theorem e6aTbl_lt {f : ℕ} {b : Tm} (h : e6aTbl f = some b) : 640 ≤ f ∧ f < 655 := by
  unfold e6aTbl at h
  split at h <;> first | (simp at h; done) | omega

theorem ext_lib : Lib.Δ ⊑ e6aΔ := Ext.layer e6aTbl (fun _ _ h => Lib.Δ_lt h)

theorem ext1 {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans ext_lib hΔ)

theorem ext3 {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans ext_lib hΔ)

theorem Δ_flatKids : e6aΔ fFlatKids = some flatKidsTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fFlatKids by decide)]; rfl

theorem Δ_compress : e6aΔ fCompress = some compressTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fCompress by decide)]; rfl

theorem Δ_compressC : e6aΔ fCompressC = some compressCTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fCompressC by decide)]; rfl

theorem Δ_bagNT : e6aΔ fBagNT = some bagNTTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fBagNT by decide)]; rfl

theorem Δ_introMany : e6aΔ fIntroMany = some introManyTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fIntroMany by decide)]; rfl

theorem Δ_forgetMany : e6aΔ fForgetMany = some forgetManyTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fForgetMany by decide)]; rfl

theorem Δ_conv : e6aΔ fConv = some convTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fConv by decide)]; rfl

theorem Δ_convNice : e6aΔ fConvNice = some convNiceTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fConvNice by decide)]; rfl

theorem Δ_joinFold : e6aΔ fJoinFold = some joinFoldTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fJoinFold by decide)]; rfl

theorem Δ_niceOf : e6aΔ fNiceOf = some niceOfTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fNiceOf by decide)]; rfl

theorem Δ_addEv : e6aΔ fAddEv = some addEvTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fAddEv by decide)]; rfl

theorem Δ_recs : e6aΔ fRecs = some recsTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fRecs by decide)]; rfl

theorem Δ_triple : e6aΔ fTriple = some tripleTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fTriple by decide)]; rfl

theorem Δ_encode : e6aΔ fEncode = some encodeTm := by
  simp [e6aΔ, layerΔ_ge e6aTbl (show 128 ≤ fEncode by decide)]; rfl

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aCompress` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `compress` (with `flatKids`)

* `flatKids_runs` : cost `100 (s+1) · sz L` for `sz X ≤ s`;
* `compress_runs` : cost `200 (s+1)² · wt t` (`wt t = 2 size t − 1`) for `sz t ≤ s`;
* `embeds_compress` : `Embeds … fCompress … compress (400 (sz t + sz (compress t) + 1)³)`.
-/

namespace Lax689794Proofs.Fun

namespace E6a

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lib1

/-! ## sizes -/

theorem sz_rt_node' (X : Finset ℕ) (ks : List RT) : sz (RT.node X ks) = sz X + sz ks + 1 := by
  simp only [sz, toVal_rt, Val.size]

theorem sz_map_le6 {α β : Type} [ToVal α] [ToVal β] (f : α → β) : ∀ l : List α,
    (∀ a ∈ l, sz (f a) ≤ sz a) → sz (l.map f) ≤ sz l
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have ih := sz_map_le6 f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, sz_cons, sz_cons]; omega

theorem sz_flatKids_le (X : Finset ℕ) : ∀ L : List RT, sz (flatKids X L) ≤ sz L
  | [] => by simp [flatKids]
  | .node Y ls :: rest => by
    have ih := sz_flatKids_le X rest
    rw [flatKids]
    by_cases hY : Y ⊆ X
    · simp only [hY, if_true]
      have := sz_append ls (flatKids X rest)
      rw [sz_cons, sz_rt_node']
      have := sz_pos Y
      omega
    · simp only [hY, if_false]
      rw [sz_cons, sz_cons, sz_rt_node']
      omega

theorem sz_compress_le : ∀ t : RT, sz (compress t) ≤ sz t := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.compress_node, sz_rt_node', sz_rt_node']
    have h1 := sz_flatKids_le X (ks.map compress)
    have h2 := sz_map_le6 compress ks ih
    omega

/-! ## the potential `wt t = 2 · size t − 1` -/

def wtR (t : RT) : ℕ := 2 * t.size - 1

theorem wtR_node (X : Finset ℕ) (ks : List RT) : wtR (.node X ks) = 2 * (ks.map RT.size).sum + 1 := by
  simp [wtR, RT.size_node]; omega

theorem sum_wtR : ∀ ks : List RT, (ks.map wtR).sum + ks.length = 2 * (ks.map RT.size).sum
  | [] => by simp
  | k :: ks => by
    have h := sum_wtR ks
    have h1 := RT.size_pos k
    simp only [List.map_cons, List.sum_cons, List.length_cons, wtR]
    omega

theorem sum_le_wtR : ∀ (ks : List RT) (cf : RT → ℕ) (C : ℕ),
    (∀ k ∈ ks, cf k ≤ C * wtR k + 3) → (ks.map cf).sum ≤ C * (ks.map wtR).sum + 3 * ks.length
  | [], _, _, _ => by simp
  | k :: ks, cf, C, h => by
    have h1 := h k (by simp)
    have ih := sum_le_wtR ks cf C (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-! ## `flatKids` -/

section flat

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') (B : ℕ)

include hΔ

theorem flatKids_runs (X : Finset ℕ) (s : ℕ) (hX : sz X ≤ s) (hB : 1000 < B) :
    ∀ L : List RT, Runs Δ' B fFlatKids [toVal X, toVal L] (toVal (flatKids X L)) (100 * (s + 1) * sz L) := by
  have hXc : X.card ≤ s := le_trans (by rw [sz_finset]; omega) hX
  intro L
  induction L with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatKids) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp; nlinarith
  | cons k rest ih =>
    obtain ⟨Y, ls⟩ := k
    have hYc : Y.card ≤ sz Y := by rw [sz_finset]; omega
    have hlsl : ls.length ≤ sz ls := length_le_sz ls
    have hsub := Lib3.subset_runs (ext3 hΔ) B (by omega) Y X (decide (Y ⊆ X)) (by simp)
    have happ := append_runs (ext1 hΔ) B ls (flatKids X rest)
    have hsl : sz (RT.node Y ls :: rest) = sz Y + sz ls + sz rest + 2 := by
      rw [sz_cons, sz_rt_node']; omega
    have hlsl' : ls.length ≤ sz ls := length_le_sz ls
    refine Runs.mk (hΔ _ _ Δ_flatKids) ?_
    rw [flatKids]
    simp only [toVal_cons, toVal_rt]
    by_cases hY : Y ⊆ X
    · simp only [hY, if_true, decide_true, toVal_true] at hsub ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply EvLe.fst; apply EvLe.var; rfl)
        apply EvLe.iteT
        · (apply Runs.evle ?hargs17596_0 ?hrun17596_0; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption))
        · (simp)
        · (apply Runs.evle ?hargs17633_0 ?hrun17633_0; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons);
           (on_goal 4 => apply Runs.evle ?hargs17633_5 ?hrun17633_5);
           (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
           (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
           (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 6 => rfl);
           (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
      · rw [hsl]
        nlinarith
    · simp only [hY, if_false, decide_false, toVal_false] at hsub ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply EvLe.fst; apply EvLe.var; rfl)
        apply EvLe.iteF
        · case hc => (apply Runs.evle ?hargs17824_0 ?hrun17824_0; (on_goal 5 => apply EvLL.cons);
                      (on_goal 3 => apply EvLe.fst);
                      (on_goal 3 => apply EvLe.var);
                      (on_goal 5 => apply EvLL.cons);
                      (on_goal 5 => apply EvLe.var);
                      (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
                      (on_goal 3 => rfl); (on_goal 3 => assumption))
        · (rfl)
        · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply Runs.evle ?hargs17861_2 ?hrun17861_2);
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp)
      · rw [hsl]
        nlinarith

theorem compress_runs (hB : 1000 < B) (s : ℕ) : ∀ t : RT, sz t ≤ s →
    Runs Δ' B fCompress [toVal t] (toVal (compress t)) (200 * (s + 1) ^ 2 * wtR t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hs
    rw [sz_rt_node'] at hs
    have hXs : sz X ≤ s := by omega
    have hks : sz ks ≤ s := by omega
    have hkid : ∀ k ∈ ks, sz k ≤ s := fun k hk => le_trans (sz_le_of_mem hk) hks
    have hc642 : fCompressC < B := by show 642 < B; omega
    have hf : ∀ k ∈ ks, Runs Δ' B fCompressC [.nat 0, toVal k] (toVal (compress k))
        (200 * (s + 1) ^ 2 * wtR k + 3) := by
      intro k hk
      have h1 := ih k hk (hkid k hk)
      refine Runs.mk (hΔ _ _ Δ_compressC) ?_
      apply EvLe.mono
      · (apply Runs.evle ?hargs18653_0 ?hrun18653_0; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · omega
    have hmap := map_runs (ext1 hΔ) B fCompressC (.nat 0) compress (fun k => 200 * (s + 1) ^ 2 * wtR k + 3) ks hf
    have hsum := sum_le_wtR ks (fun k => 200 * (s + 1) ^ 2 * wtR k + 3) (200 * (s + 1) ^ 2) (fun k _ => le_refl _)
    have hsk : sz (ks.map compress) ≤ s :=
      le_trans (sz_map_le6 compress ks (fun k _ => sz_compress_le k)) hks
    have hflat := flatKids_runs hΔ B X s hXs hB (ks.map compress)
    have hlen := length_le_sz ks
    have hw := sum_wtR ks
    have hwn := wtR_node X ks
    have hP : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hP2 : (s + 1) * s ≤ (s + 1) ^ 2 := by nlinarith
    refine Runs.mk (hΔ _ _ Δ_compress) ?_
    rw [RT.compress_node]
    simp only [toVal_rt]
    apply EvLe.mono
    · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs19419_3 ?hrun19419_3);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?hargs19419_8 ?hrun19419_8);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.lit);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.snd);
       (on_goal 12 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 8 => omega);
       (on_goal 8 => rfl); (on_goal 8 => omega); (on_goal 8 => rfl); (on_goal 8 => rfl);
       (on_goal 8 => assumption); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · rw [hwn]
      nlinarith

end flat

theorem wtR_le_sz (t : RT) : wtR t ≤ 2 * sz t := by
  have := size_le_sz t; unfold wtR; omega

section embeds

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ')

include hΔ

/-- **`compress`** (`fCompress`, argument `t`), unconditionally; output-sensitive cost of degree 3. -/
theorem embeds_compress : Embeds Δ' fCompress (fun _ : RT => True) compress
    (fun t => 400 * (sz t + sz (compress t) + 1) ^ 3) := by
  intro B t _ hfit
  have hc : 400 * (sz t + sz (compress t) + 1) ^ 3 + 3 < B := hfit.cost_lt
  have hp1 := sz_pos t
  have hp2 := sz_pos (compress t)
  have hS : 3 ≤ sz t + sz (compress t) + 1 := by omega
  have hS3 : 27 ≤ (sz t + sz (compress t) + 1) ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hS 3
  have h1000 : 1000 < B := by omega
  have h := compress_runs (Δ' := Δ') hΔ B h1000 (sz t) t le_rfl
  refine h.mono ?_
  have hw := wtR_le_sz t
  have hsq : (sz t + 1) ^ 2 ≤ (sz t + sz (compress t) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (sz t + sz (compress t) + 1) ^ 3 = (sz t + sz (compress t) + 1) ^ 2 * (sz t + sz (compress t) + 1) := by ring
  show 200 * (sz t + 1) ^ 2 * wtR t ≤ 400 * (sz t + sz (compress t) + 1) ^ 3
  rw [h3]
  have : (sz t + 1) ^ 2 * wtR t ≤ (sz t + sz (compress t) + 1) ^ 2 * (2 * (sz t + sz (compress t) + 1)) :=
    Nat.mul_le_mul hsq (by omega)
  nlinarith

end embeds

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aNice` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# the building blocks of `niceOf` — `NT.bag`, `introMany`, `forgetMany`, `conv`, the join fold
-/

namespace Lax689794Proofs.Fun

namespace E6a

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lib1

theorem card_bag_le_inner : ∀ nt : NT, nt.bag.card ≤ nt.inner
  | .leaf => by simp [NT.bag, NT.inner]
  | .intro v c => by
    have h := card_bag_le_inner c
    have := Finset.card_insert_le v c.bag
    simp only [NT.bag, NT.inner]; omega
  | .forget v c => by
    have h := card_bag_le_inner c
    have := Finset.card_erase_le (a := v) (s := c.bag)
    simp only [NT.bag, NT.inner]; omega
  | .join a b => by
    have h := card_bag_le_inner a
    simp only [NT.bag, NT.inner]; omega

theorem sum_le_wtR' : ∀ (ks : List RT) (cf : RT → ℕ) (C D : ℕ),
    (∀ k ∈ ks, cf k ≤ C * wtR k + D) → (ks.map cf).sum ≤ C * (ks.map wtR).sum + D * ks.length
  | [], _, _, _, _ => by simp
  | k :: ks, cf, C, D, h => by
    have h1 := h k (by simp)
    have ih := sum_le_wtR' ks cf C D (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- a kid's nice tree is no larger than the nice tree of the node -/
theorem niceOf_kid_size {X : Finset ℕ} {ks : List RT} {k : RT} (hk : k ∈ ks) :
    (niceOf k).size ≤ (niceOf (.node X ks)).size := by
  rcases ks with _ | ⟨k0, ks'⟩
  · simp at hk
  · have h1 := niceOf_size_cons X k0 ks'
    have h2 : (conv X (niceOf k)).size + 1 ≤ ((k0 :: ks').map (fun k' => (conv X (niceOf k')).size + 1)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun k' => (conv X (niceOf k')).size + 1) hk)
    have h3 := conv_size_kid X k
    omega

section niceOf

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') (B : ℕ)

include hΔ

theorem bag_runs (hB : 1000 < B) : ∀ nt : NT,
    Runs Δ' B fBagNT [toVal nt] (toVal nt.bag) (100 * (nt.inner + 1) ^ 2) := by
  intro nt
  induction nt with
  | leaf =>
    refine Runs.mk (hΔ _ _ Δ_bagNT) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega;
       simp)
    · simp [NT.inner, NT.bag]
  | intro v c ih =>
    have h1 := Lib3.insert_runs (ext3 hΔ) B v c.bag
    have hc := card_bag_le_inner c
    refine Runs.mk (hΔ _ _ Δ_bagNT) ?_
    simp only [NT.bag, toVal_nt_intro]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; simp; apply Runs.evle ?hargs23369_16 ?hrun23369_16;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs23369_22 ?hrun23369_22);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [NT.inner]; nlinarith
  | forget v c ih =>
    have h1 := Lib3.erase_runs (ext3 hΔ) B v c.bag
    have hc := card_bag_le_inner c
    refine Runs.mk (hΔ _ _ Δ_bagNT) ?_
    simp only [NT.bag, toVal_nt_forget]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?hargs23624_26 ?hrun23624_26; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs23624_32 ?hrun23624_32);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [NT.inner]; nlinarith
  | join a b iha ihb =>
    refine Runs.mk (hΔ _ _ Δ_bagNT) ?_
    simp only [NT.bag, toVal_nt_join]
    have h3 : (a.inner + 1) ^ 2 + 3 ≤ (a.inner + b.inner + 1 + 1) ^ 2 := by
      nlinarith [Nat.zero_le a.inner, Nat.zero_le b.inner]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply Runs.evle ?hargs23930_26 ?hrun23930_26; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [NT.inner]; nlinarith

theorem introMany_runs (hB : 1000 < B) : ∀ (l : List ℕ) (t : NT),
    Runs Δ' B fIntroMany [toVal l, toVal t] (toVal (introMany l t)) (40 * l.length + 10) := by
  intro l
  induction l with
  | nil =>
    intro t
    refine Runs.mk (hΔ _ _ Δ_introMany) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons x l ih =>
    intro t
    have h1 := ih (NT.intro x t)
    refine Runs.mk (hΔ _ _ Δ_introMany) ?_
    rw [introMany_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs24432_6 ?hrun24432_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLe.cons);
       (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp; omega

theorem forgetMany_runs (hB : 1000 < B) : ∀ (l : List ℕ) (t : NT),
    Runs Δ' B fForgetMany [toVal l, toVal t] (toVal (forgetMany l t)) (40 * l.length + 10) := by
  intro l
  induction l with
  | nil =>
    intro t
    refine Runs.mk (hΔ _ _ Δ_forgetMany) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons x l ih =>
    intro t
    have h1 := ih (NT.forget x t)
    refine Runs.mk (hΔ _ _ Δ_forgetMany) ?_
    rw [forgetMany_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs24921_6 ?hrun24921_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLe.cons);
       (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp; omega

theorem joinFold_runs (hB : 1000 < B) : ∀ (ts : List NT) (t : NT),
    Runs Δ' B fJoinFold [toVal ts, toVal t] (toVal (ts.foldl NT.join t)) (40 * ts.length + 10) := by
  intro ts
  induction ts with
  | nil =>
    intro t
    refine Runs.mk (hΔ _ _ Δ_joinFold) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons x ts ih =>
    intro t
    have h1 := ih (NT.join t x)
    refine Runs.mk (hΔ _ _ Δ_joinFold) ?_
    rw [List.foldl_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs25409_6 ?hrun25409_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLe.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLe.fst);
       (on_goal 7 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp; omega

theorem conv_runs (hB : 1000 < B) (X : Finset ℕ) (t : NT) (s : ℕ) (hX : X.card ≤ s) (ht : t.inner ≤ s) :
    Runs Δ' B fConv [toVal X, toVal t] (toVal (conv X t)) (500 * (s + 1) ^ 2) := by
  have hb := bag_runs hΔ B hB t
  have hbc := card_bag_le_inner t
  have hc1 : (X \ t.bag).card ≤ s := le_trans (Finset.card_le_card Finset.sdiff_subset) hX
  have hc2 : (t.bag \ X).card ≤ s := le_trans (Finset.card_le_card Finset.sdiff_subset) (le_trans hbc ht)
  have hd1 : Runs Δ' B Lib3.fDiffS [toVal X, toVal t.bag] (toVal ((X \ t.bag).sort (· ≤ ·)))
      (60 * (X.card + t.bag.card) + 20) := Lib3.sdiff_runs (ext3 hΔ) B X t.bag
  have hd2 : Runs Δ' B Lib3.fDiffS [toVal t.bag, toVal X] (toVal ((t.bag \ X).sort (· ≤ ·)))
      (60 * (t.bag.card + X.card) + 20) := Lib3.sdiff_runs (ext3 hΔ) B t.bag X
  have hf := forgetMany_runs hΔ B hB ((t.bag \ X).sort (· ≤ ·)) t
  rw [Finset.length_sort] at hf
  have hi := introMany_runs hΔ B hB ((X \ t.bag).sort (· ≤ ·)) (forgetMany ((t.bag \ X).sort (· ≤ ·)) t)
  rw [Finset.length_sort] at hi
  refine Runs.mk (hΔ _ _ Δ_conv) ?_
  unfold conv
  apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?hargs26575_1 ?hrun26575_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply Runs.evle ?hargs26575_7 ?hrun26575_7;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply Runs.evle ?hargs26575_9 ?hrun26575_9);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => apply EvLL.cons); (on_goal 2 => apply Runs.evle ?hargs26575_19 ?hrun26575_19);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply Runs.evle ?hargs26575_21 ?hrun26575_21);
     (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
     (on_goal 6 => rfl); (on_goal 6 => rfl); (on_goal 6 => assumption);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
     (on_goal 2 => assumption))
  · nlinarith

theorem niceOf_runs (hB : 1000 < B) (s : ℕ) : ∀ t : RT, sz t ≤ s → (niceOf t).size ≤ s →
    Runs Δ' B fNiceOf [toVal t] (toVal (niceOf t)) (1000 * (s + 1) ^ 2 * wtR t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hs hn
    rw [sz_rt_node'] at hs
    have hXs : sz X ≤ s := by omega
    have hXc : X.card ≤ s := le_trans (by rw [sz_finset]; omega) hXs
    have hks : sz ks ≤ s := by omega
    have hkid : ∀ k ∈ ks, sz k ≤ s := fun k hk => le_trans (sz_le_of_mem hk) hks
    have hkn : ∀ k ∈ ks, (niceOf k).size ≤ s := fun k hk => le_trans (niceOf_kid_size hk) hn
    have hc647 : fConvNice < B := by show 647 < B; omega
    have hP : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hf : ∀ k ∈ ks, Runs Δ' B fConvNice [toVal X, toVal k] (toVal (conv X (niceOf k)))
        (1000 * (s + 1) ^ 2 * wtR k + (500 * (s + 1) ^ 2 + 10)) := by
      intro k hk
      have h1 := ih k hk (hkid k hk) (hkn k hk)
      have hin : (niceOf k).inner ≤ s := by
        have := (inner_lt_size (niceOf k)).1; have := hkn k hk; omega
      have h2 := conv_runs hΔ B hB X (niceOf k) s hXc hin
      refine Runs.mk (hΔ _ _ Δ_convNice) ?_
      apply EvLe.mono
      · (apply Runs.evle ?hargs27820_0 ?hrun27820_0; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs27820_4 ?hrun27820_4);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · omega
    have hmap := map_runs (ext1 hΔ) B fConvNice (toVal X) (fun k => conv X (niceOf k))
      (fun k => 1000 * (s + 1) ^ 2 * wtR k + (500 * (s + 1) ^ 2 + 10)) ks hf
    have hsum := sum_le_wtR' ks (fun k => 1000 * (s + 1) ^ 2 * wtR k + (500 * (s + 1) ^ 2 + 10))
      (1000 * (s + 1) ^ 2) (500 * (s + 1) ^ 2 + 10) (fun k _ => le_refl _)
    have hlen := length_le_sz ks
    have hw := sum_wtR ks
    have hwn := wtR_node X ks
    rcases ks with _ | ⟨k, ks'⟩
    · have hi : Runs Δ' B fIntroMany [toVal X, toVal NT.leaf] (toVal (introMany (X.sort (· ≤ ·)) NT.leaf))
          (40 * X.card + 10) := by
        have := introMany_runs hΔ B hB (X.sort (· ≤ ·)) NT.leaf
        rw [Finset.length_sort] at this
        exact this
      refine Runs.mk (hΔ _ _ Δ_niceOf) ?_
      rw [niceOf_node]
      simp only [List.map_nil, toVal_rt] at hmap ⊢
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs28724_1 ?hrun28724_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl;
         rfl; simp; apply Runs.evle ?hargs28724_22 ?hrun28724_22;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.fst);
         (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · rw [hwn]
        simp only [List.map_nil, List.sum_nil, List.length_nil] at *
        nlinarith
    · have hj := joinFold_runs hΔ B hB (ks'.map (fun k' => conv X (niceOf k'))) (conv X (niceOf k))
      rw [List.length_map] at hj
      refine Runs.mk (hΔ _ _ Δ_niceOf) ?_
      rw [niceOf_node]
      simp only [List.map_cons, toVal_rt] at hmap ⊢
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs29116_1 ?hrun29116_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl;
         rfl; rfl; apply Runs.evle ?hargs29116_22 ?hrun29116_22;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
         (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · rw [hwn]
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hmap hw hlen hs ⊢
        nlinarith

end niceOf

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aEnc` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E6a

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lib1

theorem NT.size_pos_aux (t : NT) : 1 ≤ t.size := by cases t <;> simp [NT.size] <;> omega

section addEv

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') (B : ℕ)

include hΔ

theorem addEv_runs (v : ℕ) (hB : 4 < B) : ∀ nt : NT,
    Runs Δ' B fAddEv [toVal v, toVal nt] (toVal (NT.addEverywhere v nt)) (30 * nt.size) := by
  intro nt
  induction nt with
  | leaf =>
    refine Runs.mk (hΔ _ _ Δ_addEv) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLe.lit); omega; rfl; rfl; omega; rfl)
    · simp [NT.size]
  | intro u c ih =>
    refine Runs.mk (hΔ _ _ Δ_addEv) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 6 => apply Runs.evle ?hargs30173_23 ?hrun30173_23);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
       (on_goal 7 => assumption); rfl; rfl)
    · simp [NT.size]; omega
  | forget u c ih =>
    refine Runs.mk (hΔ _ _ Δ_addEv) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 6 => apply Runs.evle ?hargs30291_23 ?hrun30291_23);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
       (on_goal 7 => assumption); rfl; rfl)
    · simp [NT.size]; omega
  | join a b iha ihb =>
    refine Runs.mk (hΔ _ _ Δ_addEv) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; simp; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply Runs.evle ?hargs30412_19 ?hrun30412_19);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 3 => apply Runs.evle ?hargs30412_30 ?hrun30412_30);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); omega; rfl)
    · simp [NT.size]; omega

end addEv

theorem recs_length : ∀ (nt : NT) (b : ℕ), (NT.recs b nt).length = nt.size
  | .leaf, b => by simp [NT.recs, NT.size]
  | .intro v c, b => by simp [NT.recs, NT.size, recs_length c b]
  | .forget v c, b => by simp [NT.recs, NT.size, recs_length c b]
  | .join x y, b => by
    simp [NT.recs, NT.size, recs_length x, recs_length y]; omega

section recs

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ') (B : ℕ)

include hΔ

theorem recs_runs : ∀ (nt : NT) (b : ℕ), 8 * (b + nt.size) + 40 < B →
    Runs Δ' B fRecs [toVal b, toVal nt] (toVal (NT.recs b nt)) (60 * nt.size ^ 2) := by
  intro nt
  induction nt with
  | leaf =>
    intro b hB
    refine Runs.mk (hΔ _ _ Δ_recs) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.lit);
       (on_goal 7 => apply EvLe.lit); omega; rfl; omega; rfl; omega; rfl; omega; rfl)
    · simp [NT.size]
  | intro u c ih =>
    intro b hB
    simp only [NT.size] at hB
    have h1 := ih b (by omega)
    have h2 := append_runs (ext1 hΔ) B (NT.recs b c) [((1 : ℕ), (u, (0 : ℕ)))]
    rw [recs_length] at h2
    refine Runs.mk (hΔ _ _ Δ_recs) ?_
    simp only [NT.recs]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply Runs.evle ?hargs31498_16 ?hrun31498_16;
       (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs31498_18 ?hrun31498_18);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLe.lit); (on_goal 12 => apply EvLe.lit);
       (on_goal 15 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp [NT.size]; nlinarith
  | forget u c ih =>
    intro b hB
    simp only [NT.size] at hB
    have h1 := ih b (by omega)
    have h2 := append_runs (ext1 hΔ) B (NT.recs b c) [((2 : ℕ), (u, (0 : ℕ)))]
    rw [recs_length] at h2
    refine Runs.mk (hΔ _ _ Δ_recs) ?_
    simp only [NT.recs]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply Runs.evle ?hargs31830_16 ?hrun31830_16;
       (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs31830_18 ?hrun31830_18);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLe.lit); (on_goal 12 => apply EvLe.lit);
       (on_goal 15 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp [NT.size]; nlinarith
  | join x y ihx ihy =>
    intro b hB
    simp only [NT.size] at hB
    have hx1 := NT.size_pos_aux x
    have h1 := ihy b (by omega)
    have h2 := ihx (b + y.size) (by omega)
    have hl := length_runs (ext1 hΔ) B (NT.recs b y) (by rw [recs_length]; omega)
    rw [recs_length] at hl
    have h3 := append_runs (ext1 hΔ) B (NT.recs (b + y.size) x) [((3 : ℕ), ((0 : ℕ), b + y.size - 1))]
    rw [recs_length] at h3
    have h4 := append_runs (ext1 hΔ) B (NT.recs b y)
      (NT.recs (b + y.size) x ++ [((3 : ℕ), ((0 : ℕ), b + y.size - 1))])
    rw [recs_length] at h4
    refine Runs.mk (hΔ _ _ Δ_recs) ?_
    simp only [NT.recs, recs_length, List.append_assoc]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; simp; apply EvLe.letE; apply Runs.evle ?hargs32567_17 ?hrun32567_17;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs32567_29 ?hrun32567_29;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
       (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply Runs.evle ?hargs32567_33 ?hrun32567_33);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => assumption);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply Runs.evle ?hargs32567_49 ?hrun32567_49; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs32567_53 ?hrun32567_53);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.cons);
       (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.lit);
       (on_goal 10 => apply EvLe.sub); (on_goal 10 => apply EvLe.add);
       (on_goal 10 => apply EvLe.var);
       (on_goal 11 => apply Runs.evle ?hargs32567_65 ?hrun32567_65);
       (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 13 => rfl); (on_goal 13 => assumption);
       (on_goal 14 => apply EvLe.lit); (on_goal 22 => apply EvLe.lit);
       (on_goal 25 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => omega);
       (on_goal 5 => rfl); (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => omega); (on_goal 5 => rfl);
       (on_goal 5 => rfl); (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp [NT.size]; nlinarith

theorem triple_runs (ctx : Val) (r : ℕ × ℕ × ℕ) (hB : 0 < B) :
    Runs Δ' B fTriple [ctx, toVal r] (toVal [r.1, r.2.1, r.2.2]) 20 := by
  obtain ⟨a, b, c⟩ := r
  refine Runs.mk (hΔ _ _ Δ_triple) ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLe.lit); rfl; rfl; rfl; omega; rfl)
  · omega

theorem encode_runs (nt : NT) (hB : 8 * nt.size + 1000 < B) :
    Runs Δ' B fEncode [toVal nt] (toVal nt.encode) (200 * nt.size ^ 2) := by
  have hp := NT.size_pos_aux nt
  have hT : fTriple < B := by show 653 < B; omega
  have h1 := recs_runs hΔ B nt 0 (by omega)
  have hl : Runs Δ' B fLength [toVal (NT.recs 0 nt)] (toVal (NT.recs 0 nt).length) (8 * nt.size + 5) :=
    (length_runs (ext1 hΔ) B (NT.recs 0 nt) (by rw [recs_length]; omega)).mono (by rw [recs_length])
  have hf := flatMap_runs (ext1 hΔ) B fTriple (.nat 0) (fun r : ℕ × ℕ × ℕ => [r.1, r.2.1, r.2.2]) (fun _ => 20)
    (NT.recs 0 nt) (fun r _ => triple_runs hΔ B _ r (by omega))
  have hsum : ((NT.recs 0 nt).map (fun a : ℕ × ℕ × ℕ => 20 + 10 * [a.1, a.2.1, a.2.2].length + 20)).sum
      = nt.size * 70 := by
    have : ∀ l : List (ℕ × ℕ × ℕ), (l.map (fun a : ℕ × ℕ × ℕ => 20 + 10 * [a.1, a.2.1, a.2.2].length + 20)).sum
        = l.length * 70 := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; simp; ring
    rw [this, recs_length]
  rw [hsum] at hf
  have hv : toVal nt.encode = Val.cons (Val.nat (NT.recs 0 nt).length)
      (toVal ((NT.recs 0 nt).flatMap (fun r : ℕ × ℕ × ℕ => [r.1, r.2.1, r.2.2]))) := rfl
  refine Runs.mk (hΔ _ _ Δ_encode) ?_
  rw [hv]
  apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?hargs34245_1 ?hrun34245_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.cons; apply Runs.evle ?hargs34245_12 ?hrun34245_12;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var); (on_goal 3 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => assumption); apply Runs.evle ?hargs34245_18 ?hrun34245_18;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.lit);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · nlinarith

end recs

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aTop` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `Embeds` for `niceOf`
-/

namespace Lax689794Proofs.Fun

namespace E6a

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lib1

theorem card_vertsL_le_sz : ∀ ks : List RT, (∀ k ∈ ks, k.verts.card ≤ sz k) → (RT.vertsL ks).card ≤ sz ks
  | [], _ => by simp [RT.vertsL]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := card_vertsL_le_sz ks (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := Finset.card_union_le k.verts (RT.vertsL ks)
    rw [sz_cons]
    simp only [RT.vertsL]
    omega

/-- the number of vertices of a rooted tree is at most its cell count -/
theorem card_verts_le_sz (t : RT) : t.verts.card ≤ sz t := by
  induction t using RT.ind with
  | _ X ks ih =>
    have h1 := card_vertsL_le_sz ks ih
    have h2 := Finset.card_union_le X (RT.vertsL ks)
    have h3 : X.card ≤ sz X := by rw [sz_finset]; omega
    rw [sz_rt_node']
    show (X ∪ RT.vertsL ks).card ≤ _
    omega

section embeds

variable {Δ' : ℕ → Option Tm} (hΔ : e6aΔ ⊑ Δ')

include hΔ

/-- **`niceOf` on a connected tree**: the cost is a polynomial (degree 5) in `sz t` alone
(`niceOf_size_le` : `size (niceOf t) ≤ (|V|+2)(size t+1)`). -/
theorem embeds_niceOf_conn : Embeds Δ' fNiceOf (fun t : RT => t.Conn) niceOf
    (fun t => 8000 * (sz t + 2) ^ 5) := by
  intro B t hcn hfit
  have hc : 8000 * (sz t + 2) ^ 5 + 3 < B := hfit.cost_lt
  have hp1 := sz_pos t
  have hS : 3 ≤ sz t + 2 := by omega
  have hS5 : 243 ≤ (sz t + 2) ^ 5 := by
    calc 243 = 3 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hS 5
  have h1000 : 1000 < B := by omega
  have hV := card_verts_le_sz t
  have hsize := size_le_sz t
  have hnz := niceOf_size_le hcn
  have hnz2 : (niceOf t).size ≤ (sz t + 2) ^ 2 := by
    refine le_trans hnz ?_
    calc (t.verts.card + 2) * (t.size + 1) ≤ (sz t + 2) * (sz t + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (sz t + 2) ^ 2 := by ring
  have hs1 : sz t ≤ (sz t + 2) ^ 2 := by nlinarith
  have h := niceOf_runs (Δ' := Δ') hΔ B h1000 ((sz t + 2) ^ 2) t hs1 hnz2
  refine h.mono ?_
  have hw := wtR_le_sz t
  show 1000 * ((sz t + 2) ^ 2 + 1) ^ 2 * wtR t ≤ 8000 * (sz t + 2) ^ 5
  have hq : (sz t + 2) ^ 2 + 1 ≤ 2 * (sz t + 2) ^ 2 := by nlinarith
  have hq2 : ((sz t + 2) ^ 2 + 1) ^ 2 ≤ 4 * (sz t + 2) ^ 4 := by
    calc ((sz t + 2) ^ 2 + 1) ^ 2 ≤ (2 * (sz t + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = 4 * (sz t + 2) ^ 4 := by ring
  have hq3 : ((sz t + 2) ^ 2 + 1) ^ 2 * wtR t ≤ (4 * (sz t + 2) ^ 4) * (2 * (sz t + 2)) :=
    Nat.mul_le_mul hq2 (by omega)
  nlinarith

end embeds

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aTbl` -/

section

/-!
# the assembly interface and a worked union table E1 + E2 + E3 + E5 + E6a

**How the assembler references the table.**  `E6a.e6aTbl : ℕ → Option Tm` (ids `640 … 654`, all `≥ 128`).  Let `T` be the
assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `E6a.e6aTbl ⊑ T` then `E6a.e6aΔ ⊑ layerΔ Lib.Δ 128 T`
(`ext_asm`) and every theorem of E6a (stated for an arbitrary `Δ'` with `hΔ : e6aΔ ⊑ Δ'`) applies to `Δ' := layerΔ Lib.Δ 128 T`.
Disjointness with another table is `e6aTbl_range` (`640 ≤ f < 655`).  The E6a functions call **only** the library
(no E1–E5 function), so no `Ext5/ExtJ/ExtIP`-style hypotheses are needed.

The worked example is `asm6Tbl = asm5Tbl ∪ e6aTbl` (`asm5Tbl` of `E5Inst` = E1 ∪ E2 ∪ E3 ∪ E5).
-/

namespace Lax689794Proofs.Fun

namespace E6a

theorem e6aTbl_range {f : ℕ} {b : Tm} (h : e6aTbl f = some b) : 640 ≤ f ∧ f < 655 := e6aTbl_lt h

/-- **assembly**: `e6aTbl ⊑ T` implies `e6aΔ ⊑ layerΔ Lib.Δ 128 T` -/
theorem ext_asm (T : ℕ → Option Tm) (h : e6aTbl ⊑ T) : e6aΔ ⊑ layerΔ Lib.Δ 128 T := Ext.layer_mono h

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Defs` -/

section

set_option linter.unusedSectionVars false

/-!
# the top-level table `a1Tbl` (ids `768 … 799`) and the final union table

| id | function | arguments |
|---|---|---|
| 768 `fImproveC` | `improveC (adjOfWord x) k nt` (an `Option NT`) | `[x, k, nt]` |
| 769 `fLoop` | `loopC (adjOfWord x) k j m t` for `j + m = n` (the round loop; `m = n - j` is decided by `j = n`) | `[x, k, n, j, t]` |
| 770 `fMain` | `outWord x` | `[x]` |

`finalTbl = (E1–E6b) ∪ e6aTbl ∪ a1Tbl`, `finalΔ = layerΔ Lib.Δ 128 finalTbl`.
-/

namespace Lax689794Proofs.Fun

namespace A1

open Lib1

abbrev fImproveC : ℕ := 768

abbrev fLoop : ℕ := 769

abbrev fMain : ℕ := 770

/-- `improveC`: `extractFirst`, then `niceOf ∘ compress` on the extracted tree; environment `[x, k, nt]`. -/
def improveCTm : Tm :=
  .letE (.call E6b.fExtractFirst [V 0, V 1, V 2])
    (.ite (.isNat (V 0)) (.lit 0)
      (.cons (.lit 1) (.call E6a.fNiceOf [.call E6a.fCompress [.snd (V 0)]])))

/-- the round loop; environment `[x, k, n, j, t]`; stops when `j = n`. -/
def loopTm : Tm :=
  .ite (.eq (V 3) (V 2)) (.cons (.lit 1) (V 4))
    (.letE (.call E6a.fAddEv [V 3, V 4])
      (.letE (.call fImproveC [V 1, V 2, V 0])
        (.ite (.isNat (V 0)) (.lit 0)
          (.call fLoop [V 2, V 3, V 4, .add (V 5) (.lit 1), .snd (V 0)]))))

/-- the entry: read `n`, `k` off the word, run the rounds from the empty tree, print. -/
def mainTm : Tm :=
  .letE (.call fNth [V 0, .lit 0])
    (.letE (.call fNth [V 1, .add (.mul (V 0) (V 0)) (.lit 1)])
      (.letE (.call fLoop [V 2, V 0, V 1, .lit 0, .lit 0])
        (.ite (.isNat (V 0)) (.cons (.lit 0) (.lit 0))
          (.cons (.lit 1) (.call E6a.fEncode [.snd (V 0)])))))

/-- the table of A1 -/
def a1Tbl : ℕ → Option Tm := fun f =>
  match f with
  | 768 => some improveCTm | 769 => some loopTm | 770 => some mainTm
  | _ => none

theorem a1Tbl_lt {f : ℕ} {b : Tm} (h : a1Tbl f = some b) : 768 ≤ f ∧ f < 800 := by
  unfold a1Tbl at h
  split at h <;> first | (simp at h; done) | omega

def a1Δ : ℕ → Option Tm := layerΔ Lib.Δ 128 a1Tbl

theorem Δ_improveC : a1Δ fImproveC = some improveCTm := by
  simp [a1Δ, layerΔ_ge a1Tbl (show 128 ≤ fImproveC by decide)]; rfl

theorem Δ_loop : a1Δ fLoop = some loopTm := by
  simp [a1Δ, layerΔ_ge a1Tbl (show 128 ≤ fLoop by decide)]; rfl

theorem Δ_main : a1Δ fMain = some mainTm := by
  simp [a1Δ, layerΔ_ge a1Tbl (show 128 ≤ fMain by decide)]; rfl

/-! ## the union table -/

theorem asm6Tbl_lt {f : ℕ} {b : Tm} (h : E6b.asm6Tbl f = some b) : f < 768 := by
  unfold E6b.asm6Tbl orElseΔ at h
  rcases h2 : E4.asm4Tbl f with _ | c
  · rcases h3 : E5Tbl.e5Tbl f with _ | c'
    · rcases h4 : E6b.e6bTbl f with _ | c''
      · simp [h2, h3, h4] at h
      · exact (E6b.e6bTbl_lt h4).2
    · have := E5Tbl.e5Tbl_lt h3; omega
  · have := E6b.asm4Tbl_lt h2; omega

theorem e6aTbl_disj_asm6 : ∀ f b, E6a.e6aTbl f = some b → E6b.asm6Tbl f = none := by
  intro f b h
  have h1 := (E6a.e6aTbl_range h)
  unfold E6b.asm6Tbl orElseΔ
  rcases h2 : E4.asm4Tbl f with _ | c
  · rcases h3 : E5Tbl.e5Tbl f with _ | c'
    · rcases h4 : E6b.e6bTbl f with _ | c''
      · simp
      · have := (E6b.e6bTbl_lt h4).1; omega
    · have := E5Tbl.e5Tbl_lt h3; omega
  · have := E6b.asm4Tbl_lt h2; omega

/-- `(E1–E6b) ∪ e6aTbl` -/
def finalTbl0 : ℕ → Option Tm := orElseΔ E6b.asm6Tbl E6a.e6aTbl

theorem finalTbl0_lt {f : ℕ} {b : Tm} (h : finalTbl0 f = some b) : f < 768 := by
  unfold finalTbl0 orElseΔ at h
  rcases h1 : E6b.asm6Tbl f with _ | c
  · rw [h1] at h
    have := (E6a.e6aTbl_range (by simpa using h)).2; omega
  · exact asm6Tbl_lt h1

theorem a1Tbl_disj : ∀ f b, a1Tbl f = some b → finalTbl0 f = none := by
  intro f b h
  have h1 := (a1Tbl_lt h).1
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  have := finalTbl0_lt hc
  omega

/-- **the final table** -/
def finalTbl : ℕ → Option Tm := orElseΔ finalTbl0 a1Tbl

/-- **the final function table** -/
def finalΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 finalTbl

theorem finalTbl_lt {f : ℕ} {b : Tm} (h : finalTbl f = some b) : f < 800 := by
  unfold finalTbl orElseΔ at h
  rcases h1 : finalTbl0 f with _ | c
  · rw [h1] at h
    have := (a1Tbl_lt (by simpa using h)).2; omega
  · have := finalTbl0_lt h1; omega

/-- **the table is finite**: every id `≥ 800` is undefined -/
theorem finalΔ_none {f : ℕ} (hf : 800 ≤ f) : finalΔ f = none := by
  unfold finalΔ
  rw [layerΔ_ge finalTbl (show 128 ≤ f by omega)]
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  have := finalTbl_lt hc
  omega

theorem asm6_le_final : E6b.asm6Tbl ⊑ finalTbl :=
  Ext.trans (Ext.orElse_left _ _) (Ext.orElse_left _ _)

theorem e6a_le_final : E6a.e6aTbl ⊑ finalTbl :=
  Ext.trans (Ext.orElse_right e6aTbl_disj_asm6) (Ext.orElse_left _ _)

theorem a1_le_final : a1Tbl ⊑ finalTbl := Ext.orElse_right a1Tbl_disj

/-- the hypotheses of every E6b theorem hold in the final table -/
theorem ext6_final : E6b.Ext6 finalΔ :=
  E6b.Ext6.of_tbl
    (Ext.trans (Ext.trans (Ext.orElse_left _ _) (Ext.trans (Ext.orElse_left _ _) (Ext.orElse_left _ _)))
      asm6_le_final)
    (Ext.trans (Ext.trans (Ext.orElse_right E4.e4Tbl_disj_asm)
      (Ext.trans (Ext.orElse_left _ _) (Ext.orElse_left _ _))) asm6_le_final)
    (Ext.trans (Ext.trans (Ext.orElse_right E6b.e5Tbl_disj_asm4) (Ext.orElse_left _ _)) asm6_le_final)
    (Ext.trans (Ext.orElse_right E6b.e6bTbl_disj) asm6_le_final)

theorem ext6a_final : E6a.e6aΔ ⊑ finalΔ := E6a.ext_asm _ e6a_le_final

theorem ext_a1_final : a1Δ ⊑ finalΔ := Ext.layer_mono a1_le_final

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Imp` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# `improveC` as an F-function

`improveC adj k nt = (extractFirst adj k nt).map (niceOf ∘ compress)` and the run of `fImproveC` on the input
`(x, k, nt)`; cost `cIC M k` for every `M ≥ |x|, sz nt, mx nt`.

Preconditions: `ExtOk x k nt` (Good, width `k + 1`, `adjOfWord x` symmetric on a set containing the vertices of `nt`).
-/

namespace Lax689794Proofs.Fun

namespace A1

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord ntOk)

theorem improveC_eq_map (adj : Adj) (k : ℕ) (nt : NT) :
    improveC adj k nt = (E6b.extractFirst adj k nt).map (fun t => niceOf (compress t)) := by
  unfold improveC E6b.extractFirst
  cases tables adj k nt <;> simp

/-- the size bound of the extracted tree in terms of the nice tree -/
def sBnd (k M : ℕ) : ℕ := (2 * k + 8) * (2 * k + 6) * M

/-- the cost of `improveC` -/
def cIC (M k : ℕ) : ℕ :=
  (M * E4.cnode M k + M ^ 2 * E6b.Wx M k + 30) + 400 * (2 * sBnd k M + 1) ^ 3 + 8000 * (sBnd k M + 2) ^ 5 + 40

/-- facts about the extracted tree -/
theorem extractFirst_facts {x : List ℕ} {k : ℕ} {nt : NT} (hok : E6b.ExtOk x k nt) {t' : RT}
    (h : E6b.extractFirst (adjOfWord x) k nt = some t') :
    t'.IsTD (adjOfWord x).graph nt.under ∧ t'.Width k ∧ sz t' ≤ (2 * k + 8) * (2 * k + 6) * nt.size := by
  obtain ⟨⟨hg, hw⟩, W, hs, hW⟩ := hok
  unfold E6b.extractFirst at h
  rcases hcase : tables (adjOfWord x) k nt with _ | ⟨c, T'⟩
  · rw [hcase] at h; simp at h
  · rw [hcase] at h
    have hc : c ∈ tables (adjOfWord x) k nt := by rw [hcase]; simp
    obtain ⟨t, ht, hp, -⟩ := extract_spec (k := k) hs hg hW c hc
    simp only at h
    rw [ht] at h
    cases h
    exact ⟨hp.1, hp.2, extract_sz_le hs hg hW hw c hc t' ht⟩

theorem mx_rt_le_of_isTD {t : RT} {U : Finset ℕ} {G : SimpleGraph ℕ} (h : t.IsTD G U) {M : ℕ}
    (hM : ∀ v ∈ U, v ≤ M) : mx t ≤ M :=
  (mx_rt_le_iff t).2 fun v hv => hM v (h.verts_eq ▸ hv)

section run

variable {Δ' : ℕ → Option Tm} (hΔ : E6b.Ext6 Δ') (h6a : E6a.e6aΔ ⊑ Δ') (h1 : a1Δ ⊑ Δ')

include hΔ h6a h1

theorem improveC_runs (B : ℕ) (x : List ℕ) (k : ℕ) (nt : NT) (M Mv : ℕ) (hxM : x.length ≤ M)
    (hsM : sz nt ≤ M) (hmM : mx nt ≤ M) (hmv : mx nt ≤ Mv) (hok : E6b.ExtOk x k nt)
    (hn : (nOfWord x) ^ 2 < B) (hk : k + 2 < B) (hB : (Mv + cIC M k + 2) ^ 2 < B) :
    Runs Δ' B fImproveC [toVal x, toVal k, toVal nt] (toVal (improveC (adjOfWord x) k nt)) (cIC M k) := by
  have hsize : nt.size ≤ M := E4.size_le_M hsM
  have hcn : nt.size * E4.cnode M k ≤ M * E4.cnode M k := Nat.mul_le_mul_right _ hsize
  have hwx : nt.size ^ 2 * E6b.Wx M k ≤ M ^ 2 * E6b.Wx M k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 2)
  have hB1 : (nt.size * E4.cnode M k + nt.size ^ 2 * E6b.Wx M k + 30 + 2) ^ 2 < B := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 2) hB
    unfold cIC; omega
  have hT := E6b.extractFirst_runs hΔ B x k nt M hxM hsM hmM hok hn hk hB1
  rw [improveC_eq_map]
  rcases hcase : E6b.extractFirst (adjOfWord x) k nt with _ | t'
  · rw [hcase] at hT
    simp only [Option.map_none, toVal_none] at hT ⊢
    refine Runs.mk (h1 _ _ Δ_improveC) ?_
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs47891_1 ?hrun47891_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · unfold cIC; omega
  · obtain ⟨htd, hw, hsz⟩ := extractFirst_facts hok hcase
    rw [hcase] at hT
    simp only [Option.map_some, toVal_some] at hT ⊢
    have hunder : ∀ v ∈ nt.under, v ≤ Mv := fun v hv => le_trans (under_le_mx_nt nt hv) hmv
    have hctd := compress_isTD htd
    have hmt' : mx t' ≤ Mv := mx_rt_le_of_isTD htd hunder
    have hmc : mx (compress t') ≤ Mv := mx_rt_le_of_isTD hctd hunder
    have hszc := E6a.sz_compress_le t'
    have hS : sz t' ≤ sBnd k M := by
      unfold sBnd; exact le_trans hsz (Nat.mul_le_mul_left _ hsize)
    have hc2 : 400 * (sz t' + sz (compress t') + 1) ^ 3 ≤ 400 * (2 * sBnd k M + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have hc3 : 8000 * (sz (compress t') + 2) ^ 5 ≤ 8000 * (sBnd k M + 2) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
    have hf2 : Fits B (toVal t') (400 * (sz t' + sz (compress t') + 1) ^ 3) := by
      unfold Fits
      refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 2) hB
      show mx t' + _ + 2 ≤ _
      unfold cIC; omega
    have hf3 : Fits B (toVal (compress t')) (8000 * (sz (compress t') + 2) ^ 5) := by
      unfold Fits
      refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 2) hB
      show mx (compress t') + _ + 2 ≤ _
      unfold cIC; omega
    have hcomp := E6a.embeds_compress h6a B t' trivial hf2
    have hnice := E6a.embeds_niceOf_conn h6a B (compress t') hctd.conn hf3
    beta_reduce at hcomp hnice
    refine Runs.mk (h1 _ _ Δ_improveC) ?_
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs49440_1 ?hrun49440_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons; apply EvLe.lit;
       (on_goal 3 => apply Runs.evle ?hargs49440_21 ?hrun49440_21);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs49440_23 ?hrun49440_23);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 4 => assumption);
       omega; rfl)
    · unfold cIC; omega

end run

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Loop` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# the round loop

`loopC adj k j m t` runs the `m` rounds `j, j+1, …, j+m-1` from the nice tree `t` (of `range j`);
`decomposeC adj k (j + m) = loopC adj k j m t` when `decomposeC adj k j = some t`.

`loop_runs`: for `j + m = n` the F-function `fLoop` evaluates `[x, k, n, j, t]` to `loopC …`
within `m · cRound M k + 10` steps.  The per-round preconditions come from the math layer:
* `addEverywhere_isNiceTD` (round `j`: `range j ↦ range (j+1)`, width `k ↦ k+1`, needs `j ∉ range j`);
* `good_of_isNiceTD`, `IsNiceTD.2.2` (Width) ⇒ `ntOk`; `symmOn` on `range n` and `under = range (j+1) ⊆ range n` ⇒ `ExtOk`;
* `size_addEverywhere_le`, `sz_nt_le_size`, the invariant `size ≤ (j+2)²` (`improveC_correct`) ⇒ `sz a ≤ M`;
* `mx_nt_le_of_wf` (`Wf` from `IsNiceTD`, vertices `< n`) ⇒ `mx a ≤ n + 3`.
-/

namespace Lax689794Proofs.Fun

namespace A1

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees Lax689794Proofs.Trees.NT CT

open E4 (adjOfWord nOfWord ntOk)

/-! ## the math side -/

/-- `m` rounds starting at round `j` -/
def loopC (adj : Adj) (k : ℕ) : ℕ → ℕ → NT → Option NT
  | _, 0, t => some t
  | j, m + 1, t => (improveC adj k (NT.addEverywhere j t)).bind (fun t' => loopC adj k (j + 1) m t')

theorem decomposeC_none_add (adj : Adj) (k : ℕ) :
    ∀ m i, decomposeC adj k i = none → decomposeC adj k (i + m) = none := by
  intro m
  induction m with
  | zero => intro i h; simpa using h
  | succ m ih =>
    intro i h
    have := ih i h
    show decomposeC adj k (i + m + 1) = none
    simp [decomposeC, this]

theorem decomposeC_loop (adj : Adj) (k : ℕ) :
    ∀ m j t, decomposeC adj k j = some t → decomposeC adj k (j + m) = loopC adj k j m t := by
  intro m
  induction m with
  | zero => intro j t h; simpa [loopC] using h
  | succ m ih =>
    intro j t h
    have e : j + (m + 1) = (j + 1) + m := by omega
    rw [e]
    have hs : decomposeC adj k (j + 1) = improveC adj k (NT.addEverywhere j t) := by
      simp [decomposeC, h]
    have hl : loopC adj k j (m + 1) t = (improveC adj k (NT.addEverywhere j t)).bind
        (fun t' => loopC adj k (j + 1) m t') := rfl
    rw [hl]
    rcases hi : improveC adj k (NT.addEverywhere j t) with _ | t'
    · rw [hi] at hs
      simp [decomposeC_none_add adj k m (j + 1) hs]
    · rw [hi] at hs
      simpa using ih (j + 1) t' hs

/-- the invariant at the start of round `j` -/
def LoopInv (adj : Adj) (k j : ℕ) (t : NT) : Prop :=
  t.IsNiceTD adj.graph (Finset.range j) k ∧ t.size ≤ (j + 2) * (j + 2)

theorem loopInv_zero (adj : Adj) (k : ℕ) : LoopInv adj k 0 NT.leaf := by
  refine ⟨⟨trivial, ⟨rfl, fun u v _ hu _ => absurd hu (by simp), by simp [NT.toRT, RT.Conn, RT.ConnL]⟩,
      by intro X hX; simp [NT.toRT, RT.bags, RT.bagsL] at hX; simp [hX]⟩, by simp [NT.size]⟩

/-- after `addEverywhere j` -/
theorem round_add {adj : Adj} {k j : ℕ} {t : NT} (h : LoopInv adj k j t) :
    (NT.addEverywhere j t).IsNiceTD adj.graph (Finset.range (j + 1)) (k + 1) := by
  have := addEverywhere_isNiceTD (v := j) h.1 (by simp)
  rwa [← Finset.range_add_one] at this

/-- the step of the invariant -/
theorem round_next {adj : Adj} {W : Finset ℕ} (hs : adj.SymmOn W) {k j n : ℕ} {t : NT}
    (hj : j + 1 ≤ n) (hW : Finset.range n ⊆ W) (h : LoopInv adj k j t) {t' : NT}
    (ht' : improveC adj k (NT.addEverywhere j t) = some t') : LoopInv adj k (j + 1) t' := by
  have hadd := round_add h
  have hU : Finset.range (j + 1) ⊆ W := (Finset.range_subset_range.2 hj).trans hW
  obtain ⟨-, j2⟩ := improveC_correct hs hU hadd k
  obtain ⟨a, b⟩ := j2 t' ht'
  refine ⟨a, ?_⟩
  simpa [Finset.card_range] using b

/-- the round-`j` input tree `a = addEverywhere j t` -/
theorem round_facts {adj : Adj} {k j n : ℕ} {t : NT} (hj : j + 1 ≤ n) (h : LoopInv adj k j t) :
    (NT.addEverywhere j t).Good adj ∧ (NT.addEverywhere j t).toRT.Width (k + 1) ∧
    (NT.addEverywhere j t).under = Finset.range (j + 1) ∧
    (NT.addEverywhere j t).Wf ∧ (NT.addEverywhere j t).size ≤ 2 * ((n + 1) * (n + 1)) := by
  have hadd := round_add h
  refine ⟨good_of_isNiceTD hadd, hadd.2.2, ?_, hadd.1, ?_⟩
  · rw [NT.under_eq_vs]; exact hadd.2.1.verts_eq
  · have h1 := size_addEverywhere_le j t
    have h2 := h.2
    have h3 : (j + 2) * (j + 2) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ## the run -/

/-- the per-round cost -/
def cRound (M k : ℕ) : ℕ := 30 * M + cIC M k + 30

section run

variable {Δ' : ℕ → Option Tm} (hΔ : E6b.Ext6 Δ') (h6a : E6a.e6aΔ ⊑ Δ') (h1 : a1Δ ⊑ Δ')

include hΔ h6a h1

/-- **the round loop**: for `j + m = n`, from a nice tree of `range j` -/
theorem loop_runs (B : ℕ) (x : List ℕ) (k n M Mv Ctot : ℕ) (hnx : n = nOfWord x)
    (hs : (adjOfWord x).SymmOn (Finset.range n)) (hxM : x.length ≤ M) (hMs : 8 * ((n + 1) * (n + 1)) ≤ M)
    (hnM : n + 3 ≤ M) (hnMv : n + 3 ≤ Mv) (hk : k + 2 < B) (hCt : n * cRound M k + 10 ≤ Ctot)
    (hB : (Mv + Ctot + 2) ^ 2 < B) :
    ∀ m j (t : NT), j + m = n → LoopInv (adjOfWord x) k j t →
      Runs Δ' B fLoop [toVal x, toVal k, toVal n, toVal j, toVal t] (toVal (loopC (adjOfWord x) k j m t))
        (m * cRound M k + 10) := by
  have hnB : n + 3 < B := by
    have : n + 3 ≤ (Mv + Ctot + 2) ^ 2 := by nlinarith [Nat.zero_le (Mv + Ctot + 2)]
    omega
  intro m
  induction m with
  | zero =>
    intro j t hjm hinv
    have hj : j = n := by omega
    subst hj
    simp only [loopC, toVal_some]
    refine Runs.mk (h1 _ _ Δ_loop) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.var); omega; rfl; rfl)
    · omega
  | succ m ih =>
    intro j t hjm hinv
    have hjn : j + 1 ≤ n := by omega
    have hne : j ≠ n := by omega
    simp only [loopC]
    obtain ⟨hg, hw, hund, hwf, hsz⟩ := round_facts hjn hinv
    set a := NT.addEverywhere j t with ha
    have hszM : sz a ≤ M := by
      have := sz_nt_le_size a
      omega
    have hmxa : mx a ≤ n + 3 := by
      refine mx_nt_le_of_wf hwf (by omega) fun v hv => ?_
      rw [hund] at hv
      have := Finset.mem_range.1 hv
      omega
    have hok : E6b.ExtOk x k a :=
      ⟨⟨hg, hw⟩, Finset.range n, hs, by rw [hund]; exact Finset.range_subset_range.2 hjn⟩
    have hcR : cRound M k ≤ n * cRound M k := by
      have : 1 ≤ n := by omega
      nlinarith [Nat.zero_le (cRound M k)]
    have hnx2 : (nOfWord x) ^ 2 < B := by
      rw [← hnx]
      have : n ^ 2 ≤ (Mv + Ctot + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hIC : cIC M k ≤ Ctot := by
      have : cIC M k ≤ cRound M k := by unfold cRound; omega
      omega
    have hBi : (Mv + cIC M k + 2) ^ 2 < B :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
    have hImp := improveC_runs hΔ h6a h1 B x k a M Mv hxM hszM (by omega) (by omega) hok hnx2 hk hBi
    have hAdd := E6a.addEv_runs h6a B j (by omega) t
    have hAdd' : Runs Δ' B E6a.fAddEv [toVal j, toVal t] (toVal a) (30 * t.size) := hAdd
    have htM : t.size ≤ M := by
      have := hinv.2
      have h3 : (j + 2) * (j + 2) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : (n + 1) * (n + 1) ≤ M := by omega
      omega
    rcases hi : improveC (adjOfWord x) k a with _ | t'
    · rw [hi] at hImp
      simp only [Option.bind_none, toVal_none] at hImp ⊢
      refine Runs.mk (h1 _ _ Δ_loop) ?_
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
         simp_all; apply EvLe.letE; apply Runs.evle ?hargs57109_9 ?hrun57109_9;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs57109_19 ?hrun57109_19; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        all_goals first | omega | simp [hne]
      · have : (m + 1) * cRound M k = m * cRound M k + cRound M k := by ring
        unfold cRound at this ⊢
        omega
    · have hinv' : LoopInv (adjOfWord x) k (j + 1) t' :=
        round_next hs hjn (le_refl _) hinv hi
      have hrec := ih (j + 1) t' (by omega) hinv'
      rw [hi] at hImp
      simp only [Option.bind_some, toVal_some] at hImp ⊢
      refine Runs.mk (h1 _ _ Δ_loop) ?_
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
         simp_all; apply EvLe.letE; apply Runs.evle ?hargs57587_9 ?hrun57587_9;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs57587_19 ?hrun57587_19; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs57587_37 ?hrun57587_37; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.add); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLe.lit); (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.var);
         (on_goal 14 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
        all_goals first | omega | simp [hne]
      · have : (m + 1) * cRound M k = m * cRound M k + cRound M k := by ring
        unfold cRound at this ⊢
        omega

end run

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A2Stmt` -/

/-!
# The shared statement between the assembly A1 and the concept statements A2/A3

`DecompRun` is what the top-level functional program must deliver (A1 proves it); the two concept statements
`niceDecomposition_computable` and `improveDecomposition` are derived from it through the compiler
(`Load.compile_computes`) by A2 and A3 without looking at the program.
-/

/-! ### `Lax689794Proofs.Fun.A1Main` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# the entry `fMain`

`fMain [x] = outWord x` : read `n = x[0]`, `k = x[n²+1]`, run the `n` rounds from the empty tree, print `1 :: encode t` or `[0]`.
The correctness of the output (`outWord`) is *by definition* the value of `decomposeC` (the math layer proves that this
is a nice decomposition); this file only proves that the machine computes that value.
-/

namespace Lax689794Proofs.Fun

namespace A1

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees Lax689794Proofs.Trees.NT CT

open E4 (adjOfWord nOfWord ntOk)

theorem flat3_length : ∀ l : List (ℕ × ℕ × ℕ), (l.flatMap (fun r : ℕ × ℕ × ℕ => [r.1, r.2.1, r.2.2])).length
    = 3 * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; ring

theorem encode_length (t : NT) : (NT.encode t).length = 3 * t.size + 1 := by
  unfold NT.encode
  simp only [List.length_cons, flat3_length, E6a.recs_length]

/-- the cost of the whole run -/
def cMain (n xlen M k : ℕ) : ℕ := 28 * xlen + n * cRound M k + 200 * ((n + 2) * (n + 2)) ^ 2 + 2000

section run

variable {Δ' : ℕ → Option Tm} (hΔ : E6b.Ext6 Δ') (h6a : E6a.e6aΔ ⊑ Δ') (h1 : a1Δ ⊑ Δ')

include hΔ h6a h1

theorem main_runs (B : ℕ) (x : List ℕ) (k M Mv Cm : ℕ) (hkx : k = Load.Fmt.graphK.kw x)
    (hs : (adjOfWord x).SymmOn (Finset.range (nOfWord x))) (hxM : x.length ≤ M)
    (hMs : 8 * ((nOfWord x + 1) * (nOfWord x + 1)) ≤ M) (hnM : nOfWord x + 3 ≤ M) (hnMv : nOfWord x + 3 ≤ Mv)
    (hkB : k + 2 < B) (hnn : nOfWord x * nOfWord x + 1 < B)
    (hCm : cMain (nOfWord x) x.length M k ≤ Cm) (hB : (Mv + Cm + 2) ^ 2 < B) :
    Runs Δ' B fMain [toVal x] (toVal (A2.outWord x)) Cm := by
  set n := nOfWord x with hn
  have hkeq : k = x.getD (n * n + 1) 0 := by
    rw [hkx]; simp [Load.Fmt.kw, Load.Fmt.off, hn, nOfWord]
  have hCm' := hCm
  unfold cMain at hCm'
  have hB1 : 1 < B := by
    have : 2 ≤ (Mv + Cm + 2) ^ 2 := by nlinarith [Nat.zero_le (Mv + Cm + 2)]
    omega
  have hn0 : Runs Δ' B Lib1.fNth [toVal x, toVal 0] (toVal n) (14 * x.length + 9) :=
    E4.nth0_runs hΔ.e4 B x 0 hB1
  have hn1 : Runs Δ' B Lib1.fNth [toVal x, toVal (n * n + 1)] (toVal k) (14 * x.length + 9) := by
    rw [hkeq]; exact E4.nth0_runs hΔ.e4 B x (n * n + 1) hB1
  have hd := decomposeC_loop (adjOfWord x) k n 0 NT.leaf rfl
  simp only [Nat.zero_add] at hd
  have hloop := loop_runs hΔ h6a h1 B x k n M Mv Cm rfl hs hxM hMs hnM hnMv hkB
    (by omega) hB n 0 NT.leaf (by omega) (loopInv_zero (adjOfWord x) k)
  have hout : A2.outWord x = match loopC (adjOfWord x) k 0 n NT.leaf with
      | none => [0] | some t => 1 :: t.encode := by
    unfold A2.outWord
    rw [← hkx]
    have e : x.getD 0 0 = n := rfl
    rw [e, hd]
    try rfl
  rw [hout]
  have hnt0 : toVal (x.getD 0 0) = Val.nat n := rfl
  rcases hr : loopC (adjOfWord x) k 0 n NT.leaf with _ | t
  · rw [hr] at hloop
    simp only [toVal_none, toVal_cons, toVal_nat] at hloop ⊢
    refine Runs.mk (h1 _ _ Δ_main) ?_
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs62947_1 ?hrun62947_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs62947_12 ?hrun62947_12; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.add); (on_goal 4 => apply EvLe.mul);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
       (on_goal 10 => apply EvLe.lit); (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs62947_33 ?hrun62947_33;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
       (on_goal 10 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT; apply EvLe.isNatT;
       apply EvLe.var; rfl; rfl; simp; apply EvLe.cons; apply EvLe.lit;
       (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
      all_goals first | omega | simp
    · omega
  · rw [hr] at hloop
    have hcor := (decomposeC_correct_final (adjOfWord x) (Finset.range n) hs k n (Finset.Subset.refl _)).2 t
      (by rw [hd, hr])
    have hsize : t.size ≤ (n + 2) * (n + 2) := hcor.2
    have hE : 200 * t.size ^ 2 ≤ 200 * ((n + 2) * (n + 2)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 2)
    have hpos := E6a.NT.size_pos_aux t
    have hBe : 8 * t.size + 1000 < B := by
      have : 8 * t.size + 1000 ≤ Cm := by
        have : t.size ≤ t.size ^ 2 := by nlinarith
        omega
      have : Cm ≤ (Mv + Cm + 2) ^ 2 := by nlinarith [Nat.zero_le (Mv + Cm + 2)]
      omega
    have hEnc := E6a.encode_runs h6a B t hBe
    simp only [toVal_some, toVal_cons, toVal_nat] at hloop ⊢
    refine Runs.mk (h1 _ _ Δ_main) ?_
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs63794_1 ?hrun63794_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs63794_12 ?hrun63794_12; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.add); (on_goal 4 => apply EvLe.mul);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
       (on_goal 10 => apply EvLe.lit); (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs63794_33 ?hrun63794_33;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
       (on_goal 10 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF;
       apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons; apply EvLe.lit;
       (on_goal 3 => apply Runs.evle ?hargs63794_61 ?hrun63794_61);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); omega; rfl)
      all_goals first | omega | simp
    · omega

end run

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Arith` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# the arithmetic of the total cost

All constants are treated symbolically: `C = 2^E` with `E` an arbitrary natural `≥ 829723`; nothing is ever evaluated.

* `cIC_le`    : `cIC M k ≤ 2^33 · (M+2)^62 · 2^(103680 (k+2)^3)`;
* `cMain_le`  : for `M = 8 (|x|+1)²`, `|x| = n² + 2`: `cMain n |x| M k + 3 ≤ K x` with `K x = C · 2^(C k³) · (|x|+1)^C`.
-/

namespace Lax689794Proofs.Fun

namespace A1

/-- `2^(a e) ≤ 2^(b e)` for `a ≤ b` -/
theorem pw_mono (a b e : ℕ) (h : a ≤ b) : 2 ^ (a * e) ≤ 2 ^ (b * e) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

theorem cIC_le (M k : ℕ) : cIC M k ≤ 2 ^ 33 * ((M + 2) ^ 62 * 2 ^ (103680 * (k + 2) ^ 3)) := by
  have hcn : E4.cnode M k = (M + 1) ^ 15 * 2 ^ (4000 * (k + 2) ^ 3) := rfl
  have hwx := E6b.cost_closed M k M
  have he8 := E4.Y_ge k
  obtain ⟨e, he⟩ : ∃ e, e = (k + 2) ^ 3 := ⟨_, rfl⟩
  rw [← he] at hcn hwx he8 ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = M + 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (103680 * e) := ⟨_, rfl⟩
  rw [← hP, ← hZ]
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_two_pow
  have hMP : M + 1 ≤ P := by omega
  have hMP' : M ≤ P := by omega
  -- Y = 2^e and its powers
  have hYe : e < 2 ^ e := Nat.lt_two_pow_self
  have hk2 : (k + 2) ^ 2 ≤ e := by
    rw [he]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hY3 : (2 ^ e) ^ 3 ≤ Z := by
    rw [hZ, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY5 : (2 ^ e) ^ 5 ≤ Z := by
    rw [hZ, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4000 : 2 ^ (4000 * e) ≤ Z := by rw [hZ]; exact pw_mono 4000 103680 e (by norm_num)
  -- the size bound S
  have hS : sBnd k M ≤ 12 * (2 ^ e * P) := by
    unfold sBnd
    have h1 : (2 * k + 8) * (2 * k + 6) ≤ 12 * (k + 2) ^ 2 := by nlinarith [Nat.zero_le k]
    calc (2 * k + 8) * (2 * k + 6) * M ≤ (12 * (k + 2) ^ 2) * P := Nat.mul_le_mul h1 hMP'
      _ ≤ (12 * 2 ^ e) * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 12 * (2 ^ e * P) := by ring
  have hYP : 1 ≤ 2 ^ e * P := Nat.mul_le_mul hY1 hP1
  have hS1 : 2 * sBnd k M + 1 ≤ 25 * (2 ^ e * P) := by omega
  have hS2 : sBnd k M + 2 ≤ 14 * (2 ^ e * P) := by omega
  have hP62 : ∀ j, j ≤ 62 → P ^ j ≤ P ^ 62 := fun j hj => Nat.pow_le_pow_right hP1 hj
  -- T1
  have hT1 : M * E4.cnode M k ≤ P ^ 62 * Z := by
    rw [hcn]
    calc M * ((M + 1) ^ 15 * 2 ^ (4000 * e)) ≤ P * (P ^ 15 * Z) :=
          Nat.mul_le_mul hMP' (Nat.mul_le_mul (Nat.pow_le_pow_left hMP 15) h4000)
      _ = P ^ 16 * Z := by ring
      _ ≤ P ^ 62 * Z := Nat.mul_le_mul_right _ (hP62 16 (by norm_num))
  -- T2
  have hT2 : M ^ 2 * E6b.Wx M k ≤ P ^ 62 * Z := by
    rw [hwx, hZ]
    calc M ^ 2 * (M + 1) ^ 60 * 2 ^ (103680 * e) ≤ P ^ 2 * P ^ 60 * 2 ^ (103680 * e) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hMP' 2) (Nat.pow_le_pow_left hMP 60))
      _ = P ^ 62 * 2 ^ (103680 * e) := by rw [← pow_add]
  -- T4
  have hT4 : 400 * (2 * sBnd k M + 1) ^ 3 ≤ 6250000 * (P ^ 62 * Z) := by
    calc 400 * (2 * sBnd k M + 1) ^ 3 ≤ 400 * (25 * (2 ^ e * P)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS1 3)
      _ = 6250000 * (((2 ^ e) ^ 3) * P ^ 3) := by ring
      _ ≤ 6250000 * (Z * P ^ 62) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hY3 (hP62 3 (by norm_num)))
      _ = 6250000 * (P ^ 62 * Z) := by ring
  -- T6
  have hT6 : 8000 * (sBnd k M + 2) ^ 5 ≤ 4302592000 * (P ^ 62 * Z) := by
    calc 8000 * (sBnd k M + 2) ^ 5 ≤ 8000 * (14 * (2 ^ e * P)) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS2 5)
      _ = 4302592000 * (((2 ^ e) ^ 5) * P ^ 5) := by ring
      _ ≤ 4302592000 * (Z * P ^ 62) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hY5 (hP62 5 (by norm_num)))
      _ = 4302592000 * (P ^ 62 * Z) := by ring
  have hW : 1 ≤ P ^ 62 * Z := Nat.mul_le_mul (Nat.one_le_pow _ _ hP1) hZ1
  unfold cIC
  omega

theorem cRound_le (M k : ℕ) : cRound M k ≤ 2 ^ 34 * ((M + 2) ^ 62 * 2 ^ (103680 * (k + 2) ^ 3)) := by
  have h := cIC_le M k
  have hP1 : 1 ≤ M + 2 := by omega
  have hZ1 : 1 ≤ 2 ^ (103680 * (k + 2) ^ 3) := Nat.one_le_two_pow
  have hP62 : M + 2 ≤ (M + 2) ^ 62 := Nat.le_self_pow (by norm_num) _
  have hW : (M + 2) ^ 62 ≤ (M + 2) ^ 62 * 2 ^ (103680 * (k + 2) ^ 3) := Nat.le_mul_of_pos_right _ hZ1
  unfold cRound
  omega

/-- the polynomial part: `n · R + …` in terms of `Q = |x| + 1` -/
theorem poly_part (n xlen k : ℕ) (hn : n ≤ xlen) :
    cMain n xlen (8 * ((xlen + 1) * (xlen + 1))) k + 3 ≤
      2 ^ 283 * ((xlen + 1) ^ 125 * 2 ^ (103680 * (k + 2) ^ 3)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = xlen + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (103680 * (k + 2) ^ 3) := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_two_pow
  have hR := cRound_le (8 * (Q * Q)) k
  rw [← hZ] at hR
  have hM : 8 * ((xlen + 1) * (xlen + 1)) = 8 * (Q * Q) := by rw [hQ]
  rw [hM, ← hZ, ← hQ]
  have hQ1 : 1 ≤ Q := by omega
  have hP : 8 * (Q * Q) + 2 ≤ 16 * Q ^ 2 := by nlinarith
  have hP62 : (8 * (Q * Q) + 2) ^ 62 ≤ 2 ^ 248 * Q ^ 124 := by
    calc (8 * (Q * Q) + 2) ^ 62 ≤ (16 * Q ^ 2) ^ 62 := Nat.pow_le_pow_left hP 62
      _ = 2 ^ 248 * Q ^ 124 := by
          rw [mul_pow, ← pow_mul]
          have : (16 : ℕ) = 2 ^ 4 := by norm_num
          rw [this, ← pow_mul]
  have hR2 : cRound (8 * (Q * Q)) k ≤ 2 ^ 34 * ((2 ^ 248 * Q ^ 124) * Z) :=
    le_trans hR (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP62))
  have hnQ : n ≤ Q := by omega
  have hnR : n * cRound (8 * (Q * Q)) k ≤ 2 ^ 282 * (Q ^ 125 * Z) := by
    calc n * cRound (8 * (Q * Q)) k ≤ Q * (2 ^ 34 * ((2 ^ 248 * Q ^ 124) * Z)) := Nat.mul_le_mul hnQ hR2
      _ = (2 ^ 34 * 2 ^ 248) * (Q ^ 125 * Z) := by
          generalize 2 ^ 34 = a; generalize 2 ^ 248 = b; ring
      _ = 2 ^ 282 * (Q ^ 125 * Z) := by rw [← pow_add]
  have hQ4 : Q ^ 4 ≤ Q ^ 125 := Nat.pow_le_pow_right hQ1 (by norm_num)
  have hQ4' : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) _
  have hn2 : (n + 2) * (n + 2) ≤ 4 * (Q * Q) := by nlinarith
  have hsq : ((n + 2) * (n + 2)) ^ 2 ≤ 16 * Q ^ 4 := by
    calc ((n + 2) * (n + 2)) ^ 2 ≤ (4 * (Q * Q)) ^ 2 := Nat.pow_le_pow_left hn2 2
      _ = 16 * Q ^ 4 := by ring
  have hQZ : Q ^ 4 ≤ Q ^ 125 * Z := le_trans hQ4 (Nat.le_mul_of_pos_right _ hZ1)
  have hQZ' : Q ≤ Q ^ 125 * Z := le_trans hQ4' hQZ
  unfold cMain
  omega

/-- the exponent comparison `(k+2)³ ≤ 8 + 27 k³` -/
theorem cube_le (k : ℕ) : (k + 2) ^ 3 ≤ 8 + 27 * k ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have h1 : k + 2 ≤ 3 * k := by omega
    have h2 : (k + 2) ^ 3 ≤ (3 * k) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (3 * k) ^ 3 = 27 * k ^ 3 := by ring
    omega

/-- **the total cost is within `K x`**: `C = 2^E`, `E ≥ 829723` -/
theorem cMain_le (E n xlen k : ℕ) (hE : 829723 ≤ E) (hn : n ≤ xlen) :
    cMain n xlen (8 * ((xlen + 1) * (xlen + 1))) k + 3 ≤ 2 ^ E * 2 ^ (2 ^ E * k ^ 3) * (xlen + 1) ^ (2 ^ E) := by
  have h1 := poly_part n xlen k hn
  obtain ⟨C, hC⟩ : ∃ C, C = 2 ^ E := ⟨_, rfl⟩
  rw [← hC]
  have hC1 : 2799360 ≤ C := by
    rw [hC]
    calc 2799360 ≤ 2 ^ 22 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC2 : 125 ≤ C := by omega
  have hC3 : 2 ^ (283 + 829440) ≤ C := by
    rw [hC]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcube := cube_le k
  have hZ : 2 ^ (103680 * (k + 2) ^ 3) ≤ 2 ^ 829440 * 2 ^ (C * k ^ 3) := by
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : 2799360 * k ^ 3 ≤ C * k ^ 3 := Nat.mul_le_mul_right _ hC1
    omega
  have hQ : (xlen + 1) ^ 125 ≤ (xlen + 1) ^ C := Nat.pow_le_pow_right (by omega) hC2
  calc cMain n xlen (8 * ((xlen + 1) * (xlen + 1))) k + 3
      ≤ 2 ^ 283 * ((xlen + 1) ^ 125 * 2 ^ (103680 * (k + 2) ^ 3)) := h1
    _ ≤ 2 ^ 283 * ((xlen + 1) ^ C * (2 ^ 829440 * 2 ^ (C * k ^ 3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hZ)
    _ = (2 ^ 283 * 2 ^ 829440) * (2 ^ (C * k ^ 3) * (xlen + 1) ^ C) := by
        generalize 2 ^ 283 = a; generalize 2 ^ 829440 = b
        generalize 2 ^ (C * k ^ 3) = c; generalize (xlen + 1) ^ C = d
        ring
    _ = 2 ^ (283 + 829440) * (2 ^ (C * k ^ 3) * (xlen + 1) ^ C) := by rw [pow_add]
    _ ≤ C * (2 ^ (C * k ^ 3) * (xlen + 1) ^ C) := Nat.mul_le_mul_right _ hC3
    _ = C * 2 ^ (C * k ^ 3) * (xlen + 1) ^ C := by rw [mul_assoc]

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Final` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# `decompose_run : A2.DecompRun`

The table `finalΔ` (ids `< 800`, `A1Defs`), the entry `fMain = 770` and `C = 2^E` (`E` an abstract natural `≥ 829723`).
For `x = g ++ [k]` with `g` the word of a graph on `Fin n`: `|x| = n² + 2`, `x[0] = n`, `x[n²+1] = k`, the adjacency read
off the word is the graph's (symmetric on `range n`), and `main_runs` (A1Main) with `M = 8 (|x|+1)²`, `Mv = maxEntry x + 3`
gives the run within `cMain`, which `cMain_le` (A1Arith) bounds by `K x - 3`.
-/

namespace Lax689794Proofs.Fun

namespace A1

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lax689794.GraphWords

open Lax689794Proofs.Fun.Load (Fmt Kx Bx maxEntry)

open Lax689794Proofs.Fun.VM.Ram (KP)

open E4 (adjOfWord nOfWord)

/-! ## the admissible inputs -/

theorem d2_len {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ} {k : ℕ} (h : EncodesGraph g G) :
    (g ++ [k]).length = n * n + 2 := by
  simp [h.length_eq]; ring

theorem d2_n {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ} {k : ℕ} (h : EncodesGraph g G) :
    nOfWord (g ++ [k]) = n := by
  have h1 := h.head_eq
  have hl : 0 < g.length := by rw [h.length_eq]; omega
  unfold nOfWord
  rw [List.getD_append _ _ _ _ hl]
  exact h1

theorem d2_k {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ} {k : ℕ} (h : EncodesGraph g G) :
    Fmt.graphK.kw (g ++ [k]) = k := by
  have hn := d2_n (k := k) h
  have h1 : (g ++ [k]).getD 0 0 = n := hn
  unfold Fmt.kw Fmt.off
  rw [h1]
  simp only
  rw [List.getD_eq_getElem?_getD]
  have : (n * n + 1) = g.length := by rw [h.length_eq]; ring
  rw [this]
  simp

theorem d2_adj {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ} {k : ℕ} (h : EncodesGraph g G) :
    ∀ u v : Fin n, adjOfWord (g ++ [k]) u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u := by
  intro u v
  have hn := d2_n (k := k) h
  have hidx : 1 + u.val * n + v.val < g.length := by
    rw [h.length_eq]
    have hu := u.2
    have hv := v.2
    have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hu
    nlinarith
  have hget : (g ++ [k]).getD (1 + u.val * n + v.val) 0 = g.getD (1 + u.val * n + v.val) 0 :=
    List.getD_append _ _ _ _ hidx
  have hadj := h.adj_eq u v
  unfold adjOfWord
  rw [hn, hget, hadj]
  by_cases hA : G.Adj u v
  · simp [hA, u.2, v.2]
  · have : G.Adj u v ↔ G.Adj v u := ⟨fun h => h.symm, fun h => h.symm⟩
    simp [hA, u.2, v.2]
    exact fun hh => hA (this.2 hh)

theorem le_maxEntry {x : List ℕ} {a : ℕ} (h : a ∈ x) : a ≤ maxEntry x :=
  (mx_foldr_max_le (y := x) (M := maxEntry x)).1 le_rfl a h

/-! ## the theorem -/

theorem decompose_run_E (E : ℕ) (hE : 829723 ≤ E) :
    ∃ (Δ : ℕ → Option Tm) (N main C : ℕ), 1 ≤ C ∧ (∀ f, N ≤ f → Δ f = none) ∧
      ∀ x ∈ A2.D2, Runs Δ (Bx (A2.pC C) Fmt.graphK x) main [toVal x] (toVal (A2.outWord x))
          (Kx (A2.pC C) Fmt.graphK x) ∧
        (A2.outWord x).length ≤ Kx (A2.pC C) Fmt.graphK x := by
  refine ⟨finalΔ, 800, fMain, 2 ^ E, Nat.one_le_two_pow, fun f hf => finalΔ_none hf, ?_⟩
  rintro x ⟨n, G, g, k, rfl, henc⟩
  have hxl := d2_len (k := k) henc
  have hnw := d2_n (k := k) henc
  have hkw := d2_k (k := k) henc
  have hadj := d2_adj (k := k) henc
  have hs : (adjOfWord (g ++ [k])).SymmOn (Finset.range (nOfWord (g ++ [k]))) := by
    rw [hnw]; exact symmOn_of_encodes hadj
  set x := g ++ [k] with hx
  have hnn : n ≤ x.length := by rw [hxl]; nlinarith
  -- the numbers
  have hK : Kx (A2.pC (2 ^ E)) Fmt.graphK x = 2 ^ E * 2 ^ (2 ^ E * k ^ 3) * (x.length + 1) ^ (2 ^ E) := by
    unfold Kx A2.pC KP.k
    rw [hkw]
  have hBx : Bx (A2.pC (2 ^ E)) Fmt.graphK x =
      (maxEntry x + Kx (A2.pC (2 ^ E)) Fmt.graphK x + 2) ^ 2 + 1 := rfl
  set K := Kx (A2.pC (2 ^ E)) Fmt.graphK x with hKdef
  set M := 8 * ((x.length + 1) * (x.length + 1)) with hM
  set Cm := cMain n x.length M k with hCm
  have hCmK : Cm + 3 ≤ K := by rw [hK]; exact cMain_le E n x.length k hE hnn
  have hCm28 : 28 * x.length ≤ Cm := by rw [hCm]; unfold cMain; omega
  have hmem_n : n ≤ maxEntry x := by
    have : n ∈ x := by
      have h0 : x.getD 0 0 = n := hnw
      have : 0 < x.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this] at h0
      simp only [Option.getD_some] at h0
      rw [← h0]; exact List.getElem_mem _
    exact le_maxEntry this
  have hmem_k : k ≤ maxEntry x := le_maxEntry (by simp [hx])
  have hxM : x.length ≤ M := by rw [hM]; nlinarith
  have hMs : 8 * ((nOfWord x + 1) * (nOfWord x + 1)) ≤ M := by
    rw [hnw, hM]
    have : (n + 1) * (n + 1) ≤ (x.length + 1) * (x.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnM : nOfWord x + 3 ≤ M := by
    rw [hnw, hM]; nlinarith
  have hkB : k + 2 < (maxEntry x + K + 2) ^ 2 + 1 := by
    have : maxEntry x + K + 2 ≤ (maxEntry x + K + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hnnB : nOfWord x * nOfWord x + 1 < (maxEntry x + K + 2) ^ 2 + 1 := by
    have : maxEntry x + K + 2 ≤ (maxEntry x + K + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [hnw]; nlinarith
  have hBfit : (maxEntry x + 3 + Cm + 2) ^ 2 < (maxEntry x + K + 2) ^ 2 + 1 := by
    have : (maxEntry x + 3 + Cm + 2) ^ 2 ≤ (maxEntry x + K + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hCm' : cMain (nOfWord x) x.length M k ≤ Cm := by rw [hnw]
  have hmain := main_runs ext6_final ext6a_final ext_a1_final ((maxEntry x + K + 2) ^ 2 + 1) x k M
    (maxEntry x + 3) Cm hkw.symm hs hxM hMs hnM (by rw [hnw]; omega) hkB hnnB hCm' hBfit
  refine ⟨?_, ?_⟩
  · rw [hBx]
    exact hmain.mono (by omega)
  · -- the length of the output
    unfold A2.outWord
    rw [hkw]
    have hd := (decomposeC_correct_final (adjOfWord x) (Finset.range n) (by rw [hnw] at hs; exact hs) k n
      (Finset.Subset.refl _)).2
    have hnx : x.getD 0 0 = n := hnw
    rw [hnx]
    have hsq : 200 * ((n + 2) * (n + 2)) ^ 2 + 2000 ≤ Cm := by rw [hCm]; unfold cMain; omega
    rcases hr : decomposeC (adjOfWord x) k n with _ | t
    · simp only [List.length_cons, List.length_nil]; omega
    · have hsize := (hd t hr).2
      simp only [List.length_cons, encode_length]
      have h1 : t.size * t.size ≤ (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := Nat.mul_le_mul hsize hsize
      have h2 : ((n + 2) * (n + 2)) ^ 2 = (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := by ring
      have h3 : t.size ≤ t.size * t.size := Nat.le_mul_self t.size
      omega

/-- **`decompose_run`**: the top-level functional program computes `outWord` within `K x` steps at the tag bound `Bx`. -/
theorem verified_decompose_run : A2.DecompRun := by
  obtain ⟨E, hE⟩ : ∃ E, 829723 ≤ E := ⟨_, le_refl _⟩
  exact decompose_run_E E hE

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A2Corr` -/

/-!
# correctness and arithmetic for `niceDecomposition_computable`

* `outWord_correct`  : the output word of the exact algorithm (`decomposeC`) on `g ++ [k]` is `[0]` when the graph has no tree
  decomposition of width `k` and `1 :: D` with `NiceDecomposition G k D` otherwise (`Wrap/ImproveC.decomposeC_words_final`);
* `kw_graphK`, `fmtLen_graphK` : the format facts about `x = g ++ [k]`;
* `guard_mono`, `time_arith` : the constant chase between the compiler's guard/time (`c₀`, `κ`) and the concept's (`c`).
-/

/-! ### `Lax689794Proofs.Fun.A3Defs` -/

/-!
# the statement `ImproveRun` (the analogue of `A2.DecompRun` for the improvement stage)

The input word of `improveDecomposition` is `x = g ++ [k, l] ++ D` (`g = n :: n²` entries, `D = d :: 3d` entries); it is read off
`x` by the header `n = x[0]`: `k = x[n²+1]`, `l = x[n²+2]`, `D = drop (n²+3) x`.

* `outWord1 x` = `1 :: D` when `l ≤ k` (the decomposition already has width `≤ k`), else `outWord (g ++ [k])`;
* `D1`  : the structurally admissible inputs (a graph word, `k`, `l`, and a word `D` whose length is `1 + 3 · D[0]`);
* `pC1 C` : the cost parameters of the top-level run, `K x = (C + 100) · 2^(C·l³) · (|x|+1)^C`, `l` = the parameter entry.
-/

/-! ### `Lax689794Proofs.Fun.A3Disp` -/

/-!
# the dispatcher term

The table `Δ` delivered by `DecompRun` is abstract (it need not contain the library), so the dispatcher brings its own `take`, `drop`
at fresh ids (`tk`, `dr`), copies of `Lib1.takeTm/dropTm` with the recursive id replaced.

`dispTm tk dr mn` (environment `[x]`):

    n := x[0];  m := n·n + 1;  r := drop m x   (= k :: l :: D);
    if k < l then mn (take (m+1) x) else 1 :: D          (D = tail (tail r))
-/

/-! ### `Lax689794Proofs.Fun.A3Facts` -/

/-!
# the words `x = g ++ [k, l] ++ D`, the output word, and the numeric facts

`facts_*` read `n, k, l, D, g ++ [k]` off `x`; `outWord1_eq` evaluates `outWord1`; `maxEntry_*` and the `Kx`-monotonicity lemmas
compare the two runs (`Bx (pC C) graphK y` of the exact algorithm against `Bx (pC1 C) graphKLD x` of the dispatcher).
-/

/-! ### maximal entries -/

/-! ### `Lax689794Proofs.Fun.A3Run` -/

/-!
# `improveRun_of` — the dispatcher over the exact algorithm's table

`extΔ Δ N main` adds three functions at the fresh ids `N` (dispatcher), `N + 1` (take), `N + 2` (drop) to the table of `DecompRun`
(ids `< N`), and `improveRun_of h : ImproveRun` runs the dispatcher: for `l ≤ k` it answers `1 :: D`, otherwise it calls the
old `main` on the prefix `g ++ [k]` (`take (n² + 2) x`), weakened to the larger tag bound `Bx (pC1 C) graphKLD x`.
-/

/-! ### `Lax689794Proofs.Fun.A2Main` -/

/-!
# `niceDecomposition_computable` from `DecompRun`

`niceDecomposition_computable_of h` is the exact statement of the concept axiom
`Lax689794.Bodlaender.niceDecomposition_computable`, proved from the functional run `h : DecompRun` through the compiler
(`Load.compile_computes`): the program is the compiled one, the constant `c` dominates the compiler's constant `c₀` and
`10 κ (C + 1) + 1`, and the set of admissible inputs handed to the compiler is the singleton `{g ++ [k]}` (the concept's guard
is per input, the compiler's is per set).
-/

/-! ### `Lax689794Proofs.Fun.A3Main` -/

/-!
# `improveDecomposition` from `DecompRun`

* `NiceDecomposition.mono_width` : a nice decomposition of width `l ≤ k` is one of width `k`;
* `improveDecomposition_of h` : the exact statement of the concept axiom `Lax689794.BodlaenderKloks.improveDecomposition`, from
  `improveRun_of h` (the dispatcher) through the compiler `Load.compile_computes` with the format `graphKLD` (parameter entry `l`).

-/

/-! ### `Lax689794Proofs.Fun.Final` -/

/-!
# The two concept statements, proved

`niceDecomposition_computable` (Bodlaender–Kloks, a nice tree decomposition of width at most `k` in time
`c·2^(c·k³)·(|g|+2)^c`) and `improveDecomposition` (Bodlaender–Kloks' improvement step, in time
`c·2^(c·ℓ³)·(|input|+2)^c`), from the exact algorithm.

The algorithm is the vertex-by-vertex wrapper `decomposeC` around Bodlaender–Kloks' dynamic programming over
characteristics of partial decompositions (typical sequences, normal form, introduce/forget/join, extraction of a decomposition
from a table entry).  Its correctness is `Wrap/ImproveC` and `Chars/*`; its running time is obtained by running the
Lean functions themselves on a verified virtual machine for a first-order functional fragment (`Fun/*`), compiled to a word RAM
program by the archive's verified pipeline; the cost analysis is in `Fun/E*` and `Fun/A1*`, the concept-level transfer in `Fun/A2*`, `Fun/A3*`.
-/

end SourceModule88


theorem solution : type_of% @Lax689794Proofs.Fun.A1.verified_decompose_run := @Lax689794Proofs.Fun.A1.verified_decompose_run

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
