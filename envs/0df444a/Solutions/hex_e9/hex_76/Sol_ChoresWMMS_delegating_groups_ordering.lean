-- Prove2me | solution 1 for ChoresWMMS.delegating_groups_ordering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:14:02.883575+00:00
-- url     : https://prove2.me/submissions/280087ef-6558-47f2-944e-bfad390db850

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace DGM

def Inv (d f : ℕ → ℕ) (S : List ℕ) (a : ℕ) : Prop :=
  S.Pairwise (fun x y => x < y ∧ d x < d y ∧ f x < f y) ∧ ∀ x ∈ S, x < a

theorem step (d f : ℕ → ℕ) (S : List ℕ) (i : ℕ) (h : Inv d f S i) :
    Inv d f (delegStep d f S i) (i + 1) := by
  obtain ⟨hp, hb⟩ := h
  set S₁ := (if ∀ j ∈ S, f j < f i then S ++ [i] else S) with hS₁
  have h1 : S₁.Pairwise (fun x y => x < y ∧ f x < f y) ∧ ∀ x ∈ S₁, x < i + 1 := by
    have hp' : S.Pairwise (fun x y => x < y ∧ f x < f y) :=
      hp.imp fun h => ⟨h.1, h.2.2⟩
    by_cases hc : ∀ j ∈ S, f j < f i
    · rw [hS₁, if_pos hc]
      refine ⟨?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hp', by simp, ?_⟩
        intro a ha b hb'
        simp at hb'; subst hb'; exact ⟨hb a ha, hc a ha⟩
      · intro x hx
        simp at hx
        rcases hx with hx | hx
        · have := hb x hx; omega
        · omega
    · rw [hS₁, if_neg hc]
      exact ⟨hp', fun x hx => by have := hb x hx; omega⟩
  obtain ⟨h1p, h1b⟩ := h1
  show Inv d f (S₁.filter _) (i + 1)
  refine ⟨?_, fun x hx => h1b x (List.mem_of_mem_filter hx)⟩
  rw [List.pairwise_filter]
  refine h1p.imp_of_mem ?_
  intro x y _ hy hxy hpx _
  refine ⟨hxy.1, ?_, hxy.2⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq,
    not_and, not_le] at hpx
  exact hpx y hy hxy.1

theorem fold (d f : ℕ → ℕ) : ∀ (k : ℕ) (S : List ℕ) (a : ℕ), Inv d f S a →
    Inv d f ((List.range' a k).foldl (delegStep d f) S) (a + k) := by
  intro k
  induction k with
  | zero => intro S a h; simpa using h
  | succ k ih =>
    intro S a h
    rw [List.range'_succ, List.foldl_cons]
    have := ih _ (a + 1) (step d f S a h)
    rwa [show a + 1 + k = a + (k + 1) by omega] at this

end DGM
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DGM in
theorem solution (d f : ℕ → ℕ) (K : ℕ) :
    let D := ChoresWMMS.delegatingGroups d f K
    D.Pairwise (fun x y => x < y ∧ d x < d y ∧ f x < f y) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ D.length →
        d (delegAt D i) < d (delegAt D j) ∧ f (delegAt D i) < f (delegAt D j) := by
  intro D
  have h0 : Inv d f [1] 2 := ⟨by simp, by simp⟩
  have hP : D.Pairwise (fun x y => x < y ∧ d x < d y ∧ f x < f y) :=
    (fold d f (K - 1) [1] 2 h0).1
  refine ⟨hP, ?_⟩
  intro i j hi hij hj
  have hi' : i - 1 < D.length := by omega
  have hj' : j - 1 < D.length := by omega
  have key := List.pairwise_iff_getElem.1 hP (i - 1) (j - 1) hi' hj' (by omega)
  have ei : delegAt D i = D[i - 1] := by
    simp [delegAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have ej : delegAt D j = D[j - 1] := by
    simp [delegAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rw [ei, ej]
  exact ⟨key.2.1, key.2.2⟩
