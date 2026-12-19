-- Prove2me | solution 1 for Erdos617.no_k6_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.771105+00:00
-- url     : https://prove2.me/submissions/e75d1999-6bab-4ef4-b914-1a605f7f1ed0

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_f6.hex_be.Thm_Erdos617_cover_two_alpha2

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

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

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

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- A seven-vertex admissible set is not a clique; more precisely the clique `B` of size six
absorbs at most one neighbour of any outside vertex. -/
lemma Adm.dg_clq6_le_one {W B : Finset V} (hA : Adm G W) (hBW : B ⊆ W) (hB : B.card = 6)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h7 : (insert x B).card = 7 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have hsub : insert x B ⊆ W := Finset.insert_subset hx hBW
  have := hA _ hsub h7
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma peel_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) :
    (W \ B).card + 6 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {C : Finset V} (hA : Adm G C) (hc : C.card = 13) (hα : AlphaLe G C 2) :
    ¬ HasK6 G C := by
  rintro ⟨B, hBC, hBc, hBq⟩
  have hDc : (C \ B).card = 7 := by have := peel_card hBC hBc; omega
  by_cases hDq : Clq G (C \ B)
  · have := hA _ Finset.sdiff_subset hDc
    rw [P_of_clq hDq, hDc] at this
    omega
  · obtain ⟨x, hx, y, hy, hxy, nxy⟩ := exists_nonadj_pair hDq
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have h1 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hx) hxB
    have h2 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hy) hyB
    have hcov := cover_two_alpha2 hBC (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) hxB hyB
      hxy nxy hα
    omega
