-- Prove2me | solution 1 for FixedMachinePrec.carry_and_prune_keys
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:10:48.60516+00:00
-- url     : https://prove2.me/submissions/ae2e1f30-7d9c-4636-8584-d000bf3076b4

import Mathlib

private theorem prune_comparison {N} (rank : Fin N → ℕ) (V : Finset (Fin N)) (l : List (Finset (Fin N)))
    (x y : Fin N) (hx : x ∈ V) :
    let cmp := fun (entries : List (Finset (Fin N))) =>
      let tx := entries.findIdx (fun B => decide (x ∈ B))
      let ty := entries.findIdx (fun B => decide (y ∈ B))
      ty < tx ∨ tx = ty ∧ rank x < rank y
    let keep := fun (B : Finset (Fin N)) => decide (B ∩ V).Nonempty
    cmp (l.filter keep) → cmp l := by
  induction l with
  | nil => exact id
  | cons B l ih =>
    dsimp only at ih ⊢
    by_cases hb : (B ∩ V).Nonempty <;> by_cases bx : x ∈ B <;> by_cases by' : y ∈ B
    all_goals try exact False.elim (hb ⟨x,Finset.mem_inter.mpr ⟨bx,hx⟩⟩)
    all_goals simp_all [List.filter_cons,List.findIdx_cons]
    all_goals grind

theorem solution {N : ℕ} (rank : Fin N → ℕ) (V : Finset (Fin N)) (front tail K : List (Finset (Fin N))) (A : Finset (Fin N)) (r : ℕ) :
    let idx := fun (l : List (Finset (Fin N))) (x : Fin N) => l.reverse.findIdx (fun B => decide (x ∈ B))
    let qualifies := fun (l : List (Finset (Fin N))) (x : Fin N) => ∃ B ∈ l, x ∈ B
    let earlier := fun (l : List (Finset (Fin N))) x y => idx l y < idx l x ∨ idx l x = idx l y ∧ rank x < rank y
    let orig := front ++ A :: tail
    let carried := (A.filter fun x => r ≤ rank x) :: tail
    let pruned := K.filter fun B => (B ∩ V).Nonempty
    (∀ x, qualifies carried x ↔ qualifies orig x ∧ (idx orig x < tail.length ∨ idx orig x = tail.length ∧ r ≤ rank x)) ∧
    (∀ x, qualifies carried x → idx carried x = idx orig x) ∧
    (∀ x ∈ V, qualifies pruned x ↔ qualifies K x) ∧
    (∀ x ∈ V, ∀ y, qualifies pruned x → qualifies pruned y → earlier pruned x y → earlier K x y) := by
  classical
  let orig := front ++ A :: tail
  let carried := (A.filter fun x => r ≤ rank x) :: tail
  let idx (l : List (Finset (Fin N))) (x : Fin N) := l.reverse.findIdx fun B => decide (x ∈ B)
  let qual (l : List (Finset (Fin N))) (x : Fin N) := ∃ B ∈ l, x ∈ B
  have ltIdx (l : List (Finset (Fin N))) (x : Fin N) : idx l x < l.length ↔ qual l x := by
    unfold idx; rw [← List.length_reverse (as := l),List.findIdx_lt_length]; simp [qual]
  have oldTail (x) (h : qual tail x) : idx orig x = idx tail x ∧ idx carried x = idx tail x := by
    have hl := (ltIdx _ _).mpr h;change tail.reverse.findIdx _ < _ at hl
    simp only [orig,carried,idx,List.reverse_append,List.reverse_cons,List.append_assoc,List.findIdx_append,List.length_reverse,if_pos hl,true_and]
  have noTail (x) (h : ¬qual tail x) :
      idx orig x = tail.length + (if x ∈ A then 0 else idx front x + 1) ∧
      idx carried x = tail.length + (if x ∈ A ∧ r ≤ rank x then 0 else 1) := by
    have hn := mt (ltIdx tail x).mp h
    change ¬tail.reverse.findIdx _ < _ at hn
    by_cases hx : x ∈ A <;> by_cases hr : r ≤ rank x <;> simp [orig,carried,idx,List.reverse_append,List.reverse_cons,List.append_assoc,List.findIdx_append,hn,List.findIdx_cons,hx,hr,Nat.add_comm]
  have cq (x) : qual carried x ↔ qual tail x ∨ x ∈ A ∧ r ≤ rank x := by simp [qual,carried,or_comm]
  have oq (x) : qual orig x ↔ qual front x ∨ qual tail x ∨ x ∈ A := by simp [qual,orig]; grind
  refine ⟨?_,?_,?_,?_⟩
  · intro x;change qual carried x ↔ qual orig x ∧ _
    change qual carried x ↔ qual orig x ∧ (idx orig x < tail.length ∨ idx orig x = tail.length ∧ r ≤ rank x)
    rw [cq,oq];by_cases h : qual tail x
    · have e := (oldTail x h).1;have lt := (ltIdx _ _).mpr h;simp [h,e,lt]
    · rw [(noTail x h).1];by_cases hx : x ∈ A <;> simp [h,hx] <;> omega
  · intro x h;change idx carried x = idx orig x
    by_cases ht : qual tail x
    · exact (oldTail x ht).2.trans (oldTail x ht).1.symm
    · have good := ((cq x).mp h).resolve_left ht
      simp [good.1,good.2,(noTail x ht).1,(noTail x ht).2]
  · intro x hx; dsimp only; constructor
    · rintro ⟨B,hB,bx⟩;exact ⟨B,(List.mem_filter.mp hB).1,bx⟩
    · rintro ⟨B,hB,bx⟩;exact ⟨B,List.mem_filter.mpr ⟨hB,decide_eq_true ⟨x,Finset.mem_inter.mpr ⟨bx,hx⟩⟩⟩,bx⟩
  · intro x hx y _ _ h
    apply prune_comparison rank V K.reverse x y hx
    simpa only [List.filter_reverse] using h
