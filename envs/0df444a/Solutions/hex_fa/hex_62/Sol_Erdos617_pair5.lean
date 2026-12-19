-- Prove2me | solution 1 for Erdos617.pair5
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.76592+00:00
-- url     : https://prove2.me/submissions/02755ae1-29a1-4e8c-b0cb-e6dd1b43911f

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_8e.hex_aa.Thm_Erdos617_cr_rest2_N

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma sum_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (f : V → ℕ) :
    ∑ x ∈ N, f x = f p + f q + ∑ x ∈ rest2 N p q, f x := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [Finset.sum_insert hpn, Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W : Finset V} {v p q : V} (hv : v ∈ W) (hmin : ∀ x ∈ W, 5 ≤ dg G x W)
    (hp : p ∈ nb G v W) (hq : q ∈ nb G v W) (hpq : p ≠ q) (npq : ¬ G.Adj p q)
    (hd : dg G v W = 5) :
    2 * (dg G p (nn G v W) + dg G q (nn G v W)) + 18
      ≤ P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) := by
  have hNc : (nb G v W).card = 5 := by rw [card_nb, hd]
  have hOc : (rest2 (nb G v W) p q).card = 3 := by have := card_rest2 hp hq hpq; omega
  have hPN := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPN
  have hX : cr G (nb G v W) (nn G v W) = dg G p (nn G v W) + dg G q (nn G v W)
      + ∑ o ∈ rest2 (nb G v W) p q, dg G o (nn G v W) := by
    unfold cr; exact sum_rest2 hp hq hpq _
  have hO : ∀ o ∈ rest2 (nb G v W) p q, 4 ≤ dg G o (nb G v W) + dg G o (nn G v W) := by
    intro o ho
    have hoN := rest2_subset _ p q ho
    have := dg_split (G := G) hv hoN
    have := hmin o (nb_subset v W hoN)
    omega
  have hsum : 4 * 3 ≤ ∑ o ∈ rest2 (nb G v W) p q, (dg G o (nb G v W) + dg G o (nn G v W)) := by
    calc 4 * 3 = ∑ _o ∈ rest2 (nb G v W) p q, 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ _ := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsum
  have hcr := cr_rest2_N (G := G) hp hq hpq
  unfold cr at hcr
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  omega
