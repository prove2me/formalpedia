-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.directed_assignment_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:20:19.551932+00:00
-- url     : https://prove2.me/submissions/0b2ff514-0713-4b8d-893e-9b9ace1ece25

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTArbNet

/-- the core identity, by induction on the edge list -/
lemma core (V U : Finset ℕ) (hUV : U ⊆ V) (r : ℕ) (hr : r ∉ V) (l : List (Arc × ℝ))
    (hE : ∀ e ∈ l, e.1.tail ∈ V ∧ e.1.head ∈ V) :
    (l.map fun e => if e.1.head ∈ insert r V \ U ∧ e.1.tail ∈ U then e.2 else 0).sum +
      (l.map fun e => if e.1.tail ∈ insert r V \ U ∧ e.1.head ∈ U
        then e.1.capacity - e.2 else 0).sum -
      (U.sum fun v => (l.map fun e => (if e.1.tail = v then e.2 else 0) +
        (if e.1.head = v then e.1.capacity - e.2 else 0)).sum) =
      -(l.map fun e => if e.1.tail ∈ U ∧ e.1.head ∈ U then e.1.capacity else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have ih' := ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
    obtain ⟨hx, hy⟩ := hE e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    have hs : (U.sum fun v => ((if e.1.tail = v then e.2 else 0) +
          (if e.1.head = v then e.1.capacity - e.2 else 0)) +
        (l.map fun e => (if e.1.tail = v then e.2 else 0) +
          (if e.1.head = v then e.1.capacity - e.2 else 0)).sum) =
        ((if e.1.tail ∈ U then e.2 else 0) + (if e.1.head ∈ U then e.1.capacity - e.2 else 0)) +
        (U.sum fun v => (l.map fun e => (if e.1.tail = v then e.2 else 0) +
          (if e.1.head = v then e.1.capacity - e.2 else 0)).sum) := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq]
    rw [hs]
    have hxr : e.1.tail ≠ r := fun h => hr (h ▸ hx)
    have hyr : e.1.head ≠ r := fun h => hr (h ▸ hy)
    have hA : (e.1.head ∈ insert r V \ U ∧ e.1.tail ∈ U) ↔ (e.1.head ∉ U ∧ e.1.tail ∈ U) := by
      simp [mem_sdiff, hy]
    have hB : (e.1.tail ∈ insert r V \ U ∧ e.1.head ∈ U) ↔ (e.1.tail ∉ U ∧ e.1.head ∈ U) := by
      simp [mem_sdiff, hx]
    simp only [hA, hB]
    by_cases h1 : e.1.tail ∈ U <;> by_cases h2 : e.1.head ∈ U <;>
      simp only [h1, h2, not_true, not_false_eq_true, and_true, true_and, and_false, false_and,
        if_true, if_false] <;> linarith

end CCTArbNet

open CCTArbNet in
theorem solution (V : Finset ℕ) (r : ℕ) (hr : r ∉ V) (q : ℝ) (edges : List (Arc × ℝ))
    -- undirected edge records {x, y} with weight c, loopless, and share s assigned to x
    (hE : ∀ e ∈ edges, e.1.tail ∈ V ∧ e.1.head ∈ V ∧ e.1.tail ≠ e.1.head) :
    -- a v = total share assigned at v
    let load : ℕ → ℝ := fun v => (edges.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    -- shares directed to their endpoint from the other endpoint, plus r → v of weight q - a v
    let D : Network := ⟨insert r V,
      (edges.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (edges.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    -- c(E[U]) = weight of the edges with both ends in U
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.1.tail ∈ U ∧ e.1.head ∈ U then e.1.capacity else 0).sum
    -- a feasible assignment yields a valid network ...
    ((∀ e ∈ edges, 0 ≤ e.2 ∧ e.2 ≤ e.1.capacity) → (∀ v ∈ V, load v ≤ q) → D.Valid) ∧
    -- ... whose rooted cut values are q |U| - c(E[U]) ...
    (∀ U ⊆ V, cut D U = q * U.card - inside U) ∧
    -- ... singletons cost exactly q ...
    (∀ v ∈ V, cut D {v} = q) ∧
    -- ... so the rooted minimum is below q exactly when some U, |U| ≥ 2, has c(E[U]) > q(|U| - 1)
    ((∃ U, RootSide D r U ∧ cut D U < q) ↔
      ∃ U ⊆ V, 2 ≤ U.card ∧ q * ((U.card : ℝ) - 1) < inside U) := by
  intro load D inside
  have hcut : ∀ U ⊆ V, cut D U = q * U.card - inside U := by
    intro U hUV
    show weight D (insert r V \ U) U = _
    unfold weight
    simp only [D, List.map_append, List.sum_append, List.map_map]
    have h3 : ((V.toList.map ((fun e : Arc => if e.tail ∈ insert r V \ U ∧ e.head ∈ U
        then e.capacity else 0) ∘ fun v => (⟨r, v, q - load v⟩ : Arc))).sum) =
        U.sum fun v => q - load v := by
      rw [sum_map_toList]
      simp only [Function.comp]
      have hrU : r ∈ insert r V \ U := mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hr (hUV h)⟩
      simp only [hrU, true_and]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hUV]
    rw [h3, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hc := core V U hUV r hr edges (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩)
    simp only [load] at hc ⊢
    show _ = q * U.card - inside U
    simp only [inside, Function.comp_def]
    linarith
  have hsing : ∀ v ∈ V, inside {v} = 0 := by
    intro v _
    simp only [inside]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [mem_singleton] at h1 h2
    exact (hE e he).2.2 (h1.trans h2.symm)
  refine ⟨?_, hcut, ?_, ?_⟩
  · intro hs hq e he
    simp only [D, List.mem_append, List.mem_map] at he
    rcases he with (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) | ⟨v, hv, rfl⟩
    · exact ⟨mem_insert_of_mem (hE e' he').2.1, mem_insert_of_mem (hE e' he').1, (hs e' he').1⟩
    · exact ⟨mem_insert_of_mem (hE e' he').1, mem_insert_of_mem (hE e' he').2.1,
        by linarith [(hs e' he').2]⟩
    · rw [mem_toList] at hv
      exact ⟨mem_insert_self _ _, mem_insert_of_mem hv, by linarith [hq v hv]⟩
  · intro v hv
    rw [hcut {v} (singleton_subset_iff.mpr hv), hsing v hv]
    simp
  · constructor
    · rintro ⟨U, ⟨hUV', hne, hrU⟩, hlt⟩
      have hUV : U ⊆ V := by
        intro x hx
        rcases mem_insert.mp (hUV' hx) with h | h
        · exact absurd (h ▸ hx) hrU
        · exact h
      rw [hcut U hUV] at hlt
      refine ⟨U, hUV, ?_, by linarith⟩
      by_contra h2
      have h1 : U.card = 1 := by
        have := hne.card_pos; omega
      obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      rw [hsing v (hUV (mem_singleton_self v))] at hlt
      simp at hlt
    · rintro ⟨U, hUV, h2, hlt⟩
      refine ⟨U, ⟨fun x hx => mem_insert_of_mem (hUV hx), card_pos.mp (by omega),
        fun h => hr (hUV h)⟩, ?_⟩
      rw [hcut U hUV]
      linarith
