-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:21:39.45815+00:00
-- url     : https://prove2.me/submissions/a724f35e-cc02-4bd3-87c5-a5fcc6ec27c7

import Mathlib
import Definitions.hex_d0.hex_a8.Def_EvenCycleTuran_BipC6C8_Setting
open Finset SimpleGraph

/-- Eight distinct vertices with consecutive (cyclic) adjacencies give a copy of `C₈`. -/
theorem bipc6c8_not_c8free {V : Type*} {G : SimpleGraph V} (u : Fin 8 → V)
    (hu : Function.Injective u) (hadj : ∀ i : Fin 8, G.Adj (u i) (u (i + 1))) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  intro h
  apply h 8 rfl
  refine ⟨⟨⟨u, fun {i j} hij => ?_⟩, hu⟩⟩
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have : i = j + 1 := by rw [← hij]; abel
    subst this; exact (hadj j).symm
  · have : j = i + 1 := by rw [← hij]; abel
    subst this; exact hadj i

theorem bipc6c8_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B) {x y : V}
    (h : G.Adj x y) : x ∈ A ↔ y ∉ A := by
  rcases hAB.2.2 x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun _ hyA => Finset.disjoint_left.mp hAB.1 hyA hy, fun _ => hx⟩
  · exact ⟨fun hxA => (Finset.disjoint_left.mp hAB.1 hxA hx).elim, fun hn => (hn hy).elim⟩

/-- An 8-cycle `x₀ x₁ … x₇ x₀` on eight distinct vertices contradicts `C₈`-freeness. -/
theorem bipc6c8_cycle8 {V : Type*} {G : SimpleGraph V} (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (hn : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup) (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2)
    (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (h56 : G.Adj x5 x6) (h67 : G.Adj x6 x7) (h70 : G.Adj x7 x0) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  refine bipc6c8_not_c8free ![x0, x1, x2, x3, x4, x5, x6, x7] ?_ ?_
  · rw [← List.nodup_ofFn]; exact hn
  · intro i; fin_cases i <;> assumption

/-- Pick a vertex of a fat pair's common neighbourhood outside a 3-set. -/
theorem bipc6c8_fresh {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : Finset V} (hp : EvenCycleTuran.BipC6C8.IsFatPair G p) (a b c : V) :
    ∃ z ∈ EvenCycleTuran.BipC6C8.commonNbrs G p, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have h3 : ({a, b, c} : Finset V).card < (EvenCycleTuran.BipC6C8.commonNbrs G p).card :=
    lt_of_le_of_lt Finset.card_le_three (by have := hp.2; omega)
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  exact ⟨z, hz, hz'⟩

theorem bipc6c8_mem_commonNbrs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b z : V}
    (h : z ∈ EvenCycleTuran.BipC6C8.commonNbrs G {a, b}) : G.Adj a z ∧ G.Adj b z := by
  classical
  unfold EvenCycleTuran.BipC6C8.commonNbrs at h
  simp at h
  exact h

theorem bipc6c8_claim3_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsHexagon G v)
    (hfat : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2}) :
    ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 3} := by
  intro hfat'
  obtain ⟨a, ha, ha1, ha3, ha5⟩ := bipc6c8_fresh hfat (v 1) (v 3) (v 5)
  obtain ⟨b, hb, hb0, hb2, hb4⟩ := bipc6c8_fresh hfat' (v 0) (v 2) (v 4)
  obtain ⟨ha0, ha2⟩ := bipc6c8_mem_commonNbrs ha
  obtain ⟨hb1, hb3⟩ := bipc6c8_mem_commonNbrs hb
  have e01 := hv.2 0
  have e12 := hv.2 1
  have e23 := hv.2 2
  have e34 := hv.2 3
  have e45 := hv.2 4
  have e50 := hv.2 5
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45 e50
  have s01 := bipc6c8_side hAB e01
  have s12 := bipc6c8_side hAB e12
  have s23 := bipc6c8_side hAB e23
  have s34 := bipc6c8_side hAB e34
  have s45 := bipc6c8_side hAB e45
  have s0a := bipc6c8_side hAB ha0
  have s1b := bipc6c8_side hAB hb1
  have hinj := hv.1
  have d : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun i j h e => h (hinj e)
  have d01 := d 0 1 (by decide); have d02 := d 0 2 (by decide); have d03 := d 0 3 (by decide)
  have d04 := d 0 4 (by decide); have d05 := d 0 5 (by decide); have d12 := d 1 2 (by decide)
  have d13 := d 1 3 (by decide); have d14 := d 1 4 (by decide); have d15 := d 1 5 (by decide)
  have d23 := d 2 3 (by decide); have d24 := d 2 4 (by decide); have d25 := d 2 5 (by decide)
  have d34 := d 3 4 (by decide); have d35 := d 3 5 (by decide); have d45 := d 4 5 (by decide)
  have side : (a ∈ A ↔ v 4 ∉ A) ∧ (b ∈ A ↔ a ∉ A) ∧ (b ∈ A ↔ v 3 ∉ A) ∧ (b ∈ A ↔ v 5 ∉ A) := by
    clear d hinj hb ha hfat hfat' hv
    by_cases h0 : v 0 ∈ A <;> by_cases h1 : v 1 ∈ A <;> by_cases h2 : v 2 ∈ A <;>
      by_cases h3 : v 3 ∈ A <;> by_cases h4 : v 4 ∈ A <;> by_cases h5 : v 5 ∈ A <;>
      by_cases ha' : a ∈ A <;> by_cases hb' : b ∈ A <;> simp_all
  apply bipc6c8_cycle8 (v 0) a (v 2) (v 1) b (v 3) (v 4) (v 5) _ ha0 ha2.symm e12.symm hb1 hb3.symm
    e34 e45 e50 hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact G.ne_of_adj ‹_› | exact (G.ne_of_adj ‹_›).symm | (intro h; rw [h] at side; simp only [iff_not_self, false_and, and_false] at side)

theorem bipc6c8_claim3_mirror {V : Type*} (G : SimpleGraph V) (v : Fin 6 → V)
    (hv : EvenCycleTuran.BipC6C8.IsHexagon G v) :
    EvenCycleTuran.BipC6C8.IsHexagon G (fun i => v (2 - i)) := by
  refine ⟨hv.1.comp (sub_right_injective (b := (2 : Fin 6))), fun i => ?_⟩
  have h := hv.2 (2 - i - 1)
  have e1 : (2 - i - 1 + 1 : Fin 6) = 2 - i := by abel
  have e2 : (2 - (i + 1) : Fin 6) = 2 - i - 1 := by abel
  rw [e1] at h
  simp only [e2]
  exact h.symm

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsHexagon G v)
    (hfat : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2}) :
    ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 3} ∧
      ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 5} := by
  refine ⟨bipc6c8_claim3_aux G A B hAB hC8 v hv hfat, ?_⟩
  have h := bipc6c8_claim3_aux G A B hAB hC8 _ (bipc6c8_claim3_mirror G v hv)
  have e0 : (2 - 0 : Fin 6) = 2 := by decide
  have e1 : (2 - 1 : Fin 6) = 1 := by decide
  have e2 : (2 - 2 : Fin 6) = 0 := by decide
  have e3 : (2 - 3 : Fin 6) = 5 := by decide
  simp only [e0, e1, e2, e3] at h
  rw [Finset.pair_comm (v 2) (v 0)] at h
  exact h hfat
