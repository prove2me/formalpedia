-- Prove2me | solution 1 for PolymatroidCover.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:46:25.699788+00:00
-- url     : https://prove2.me/submissions/726c6657-e3a3-4a71-be33-4c7fc40e0e51

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq

open PolymatroidCover

theorem pc33_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc33_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc33_blockSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    blockSet (L ++ [x]) j = if x.color = j then blockSet L j ∪ x.block else blockSet L j := by
  unfold blockSet
  by_cases hc : x.color = j
  · ext y
    simp only [hc, if_true, Finset.mem_union, pc33_mem_foldr]
    simp [List.filter_append, hc, or_comm]
  · simp [List.filter_append, hc]

theorem pc33_step {n k : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n) (L : List (Layer n k)) (x : Layer n k)
    (hadd : IsAddingPair f h L x.add x.color)
    (hblk : IsBlockingSet f col L x.add x.color x.block) (hne : x.block.Nonempty)
    (ih : defic f (addSet L x.color ∪ blockSet L x.color) ≤ -((addSet L x.color).card : ℤ)) :
    defic f (addSet (L ++ [x]) x.color ∪ blockSet (L ++ [x]) x.color) ≤
      -((addSet (L ++ [x]) x.color).card : ℤ) := by
  rw [pc33_addSet_snoc, pc33_blockSet_snoc, if_pos rfl, if_pos rfl]
  set A := addSet L x.color
  set U := A ∪ blockSet L x.color with hU
  have hpa := hadd.2
  unfold marg at hpa
  rw [← hU] at hpa
  have hl := hloop x.add
  have haU : x.add ∉ U := by
    intro ha
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hpa
    omega
  have haA : x.add ∉ A := fun ha => haU (Finset.mem_union_left _ ha)
  rw [← Finset.insert_eq] at hpa
  have hdi : defic f (insert x.add U) = defic f U := by
    unfold defic
    rw [Finset.sum_insert haU]
    linarith
  -- the minimizer value is ≤ value at ∅ = 0, and ≠ 0 by minimality
  have h0 : deficCond f x.block (insert x.add U) ≤ deficCond f ∅ (insert x.add U) :=
    hblk.2.1 ∅ (Finset.empty_subset _)
  have hz : deficCond f ∅ (insert x.add U) = 0 := by simp [deficCond]
  have hneq : deficCond f x.block (insert x.add U) ≠ 0 := by
    intro heq
    have := hblk.2.2 ∅ (Finset.empty_subset _) (by
      show deficCond f ∅ (insert x.add U) = deficCond f x.block (insert x.add U)
      rw [hz, heq])
    exact hne.ne_empty this.symm
  have hlt : deficCond f x.block (insert x.add U) ≤ -1 := by
    rw [hz] at h0; omega
  unfold deficCond at hlt
  have hset : insert x.add A ∪ (blockSet L x.color ∪ x.block) = x.block ∪ insert x.add U := by
    ext y; simp [hU]; tauto
  rw [hset, Finset.card_insert_of_notMem haA]
  push_cast
  linarith

theorem pc33_prefix {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf0 : f ∅ = 0) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    ∀ t ≤ T.length, defic f (addSet (T.take t) j ∪ blockSet (T.take t) j) ≤
      -((addSet (T.take t) j).card : ℤ) := by
  intro t
  induction t with
  | zero => intro _; simp [addSet, blockSet, defic, hf0]
  | succ t ih =>
    intro ht
    have ht' : t < T.length := ht
    have ih := ih ht'.le
    rw [List.take_succ_eq_append_getElem ht']
    obtain ⟨hadd, hblk, hne⟩ := hT t ht'
    by_cases hc : (T[t]'ht').color = j
    · subst hc
      exact pc33_step f hloop col h _ _ hadd hblk hne ih
    · rw [pc33_addSet_snoc, pc33_blockSet_snoc, if_neg hc, if_neg hc]
      exact ih

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    (f (addSet T j ∪ blockSet T j) : ℤ) ≤
      (∑ e ∈ addSet T j ∪ blockSet T j, (f {e} : ℤ)) - ((addSet T j).card : ℤ) := by
  have := pc33_prefix f hf.1 hloop col h T hT j T.length le_rfl
  rw [List.take_length] at this
  unfold defic at this
  linarith
