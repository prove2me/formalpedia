-- Prove2me | solution 1 for PopularMixed.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:11:18.288936+00:00
-- url     : https://prove2.me/submissions/4af73d74-a3ba-4213-952f-bf31d6313961

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_78.hex_b7.Def_PopularMixed_MixedLP
import Definitions.hex_da.hex_f1.Def_PopularMixed_LP2

open PopularMixed

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (y : G.EdgeT → ℝ) (β : A ⊕ B → ℝ) :
    (G.LP2.DualFeasible y β ↔ G.LP2.Feasible (Sum.elim y fun u => -β u)) ∧
      G.LP2.dualObjective y β = -G.LP2.objective (Sum.elim y fun u => -β u) := by
  classical
  let L := G.LP2
  have skew (i j : G.EdgeT) : L.P i (.inl j) = - L.P j (.inl i) := by
    have swap (r s : ℕ) : (if r < s then (1:ℝ) else if s < r then -1 else 0) =
        -(if s < r then (1:ℝ) else if r < s then -1 else 0) := by
      rcases lt_trichotomy r s with h|h|h <;> simp [*, not_lt_of_ge, le_of_lt]
    rcases i with ⟨⟨a,b⟩,hi⟩ | (a|b) <;> rcases j with ⟨⟨c,d⟩,hj⟩ | (c|d) <;>
      simp only [L, Instance.LP2, Instance.coefVA, Instance.coefVB, Instance.coefNbr]
    · by_cases hac : a = c <;> by_cases hbd : b = d
      · subst c; subst d; simp
      · subst c; simp [hbd, Ne.symm hbd, swap (G.rankA a b) (G.rankA a d)]
      · subst d; simp [hac, Ne.symm hac, swap (G.rankB b a) (G.rankB b c)]
      · simp [hac, hbd, Ne.symm hac, Ne.symm hbd]
    all_goals simp [eq_comm]
  have inc (i : G.EdgeT) (u : A ⊕ B) : L.P i (.inr u) = L.Q u (.inl i) := by
    rcases i with ⟨⟨a,b⟩,hi⟩ | (a|b) <;> rcases u with c|d <;>
      simp [L, Instance.LP2, Instance.coefInc, eq_comm]
  let z := Sum.elim y fun u => -β u
  have cover (i : G.EdgeT) : (∑ k, L.P i k * z k) =
      -((∑ j, L.P j (.inl i) * y j) + ∑ u, L.Q u (.inl i) * β u) := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, neg_add]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [skew, neg_mul])
    · simp_rw [inc]
  have eqrow (u : A ⊕ B) : (∑ k, L.Q u k * z k) = ∑ j, L.P j (.inr u) * y j := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, inc]
    have hzero (v : A ⊕ B) : L.Q u (.inr v) = 0 := rfl
    simp only [hzero,zero_mul,Finset.sum_const_zero,add_zero]
  constructor
  · change L.DualFeasible y β ↔ L.Feasible z
    constructor
    · rintro ⟨hy,hd⟩
      refine ⟨fun i => ?_, fun u => ?_, ?_⟩
      · rw [cover]; exact neg_nonneg.mpr ((hd (.inl i)).1 trivial)
      · rw [eqrow]
        simpa [L,Instance.LP2] using (hd (.inr u)).2 (by simp [L,Instance.LP2])
      · rintro (i|u) hh
        · exact hy i
        · exact False.elim hh
    · rintro ⟨hc,he,hn⟩
      refine ⟨fun i => hn (.inl i) trivial, ?_⟩
      rintro (i|u)
      · refine ⟨fun _ => ?_, fun h => (h trivial).elim⟩
        have hh := hc i
        rw [cover] at hh
        exact neg_nonneg.mp hh
      · refine ⟨fun h => h.elim, fun _ => ?_⟩
        have hh := he u
        rw [eqrow] at hh
        simpa [L,Instance.LP2] using hh
  · simp [MixedLP.dualObjective, MixedLP.objective, Instance.LP2, Fintype.sum_sum_type]
