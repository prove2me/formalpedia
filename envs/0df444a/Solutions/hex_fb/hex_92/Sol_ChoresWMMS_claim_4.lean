-- Prove2me | solution 1 for ChoresWMMS.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:10.408412+00:00
-- url     : https://prove2.me/submissions/05e30481-c451-4b98-a5c6-0c32ae5ac0d1

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS.C4

theorem step_inv (d f : ℕ → ℕ) (S : List ℕ) (i : ℕ)
    (hS : S.Pairwise (fun x y => d x < d y ∧ f x < f y)) (hlt : ∀ x ∈ S, x < i) :
    (delegStep d f S i).Pairwise (fun x y => d x < d y ∧ f x < f y) ∧
      ∀ x ∈ delegStep d f S i, x < i + 1 := by
  unfold delegStep
  simp only
  set S₁ := if ∀ j ∈ S, f j < f i then S ++ [i] else S with hS₁
  have hmem : ∀ x ∈ S₁, x < i + 1 := by
    intro x hx
    rw [hS₁] at hx
    split_ifs at hx
    · rcases List.mem_append.mp hx with h | h
      · have := hlt x h; omega
      · simp at h; omega
    · have := hlt x hx; omega
  refine ⟨?_, fun x hx => hmem x (List.mem_of_mem_filter hx)⟩
  rw [List.pairwise_filter]
  rw [hS₁]
  split_ifs with hcond
  · rw [List.pairwise_append]
    refine ⟨hS.imp (fun h _ _ => h), by simp, ?_⟩
    intro x hx y hy hkx hky
    simp only [List.mem_singleton] at hy
    subst hy
    refine ⟨?_, hcond x hx⟩
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, not_and, not_le] at hkx
    exact hkx y (List.mem_append_right _ (List.mem_singleton_self _)) (hlt x hx)
  · exact hS.imp (fun h _ _ => h)

theorem fold_inv (d f : ℕ → ℕ) : ∀ (n s : ℕ) (S : List ℕ),
    S.Pairwise (fun x y => d x < d y ∧ f x < f y) → (∀ x ∈ S, x < s) →
    ((List.range' s n).foldl (delegStep d f) S).Pairwise (fun x y => d x < d y ∧ f x < f y) := by
  intro n
  induction n with
  | zero => intro s S hS _; simpa using hS
  | succ n ih =>
    intro s S hS hlt
    rw [List.range'_succ, List.foldl_cons]
    obtain ⟨h1, h2⟩ := step_inv d f S s hS hlt
    exact ih (s + 1) _ h1 h2

theorem deleg_pairwise (d f : ℕ → ℕ) (K : ℕ) :
    (delegatingGroups d f K).Pairwise (fun x y => d x < d y ∧ f x < f y) := by
  unfold delegatingGroups
  apply fold_inv d f (K - 1) 2 [1] (by simp)
  intro x hx; simp at hx; omega

theorem claim_4_core (d f : ℕ → ℕ) (K i j : ℕ) (hi : 0 < i) (hij : i < j)
    (hjt : j ≤ (delegatingGroups d f K).length) :
    d (delegAt (delegatingGroups d f K) i) < d (delegAt (delegatingGroups d f K) j) ∧
      f (delegAt (delegatingGroups d f K) i) < f (delegAt (delegatingGroups d f K) j) := by
  set D := delegatingGroups d f K
  have hP := deleg_pairwise d f K
  rw [List.pairwise_iff_getElem] at hP
  have hi' : i - 1 < D.length := by omega
  have hj' : j - 1 < D.length := by omega
  have key := hP (i - 1) (j - 1) hi' hj' (by omega)
  unfold delegAt
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact key

end ChoresWMMS.C4

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del) (i j : ℕ) (hi : 0 < i) (hij : i < j)
    (hjt : j ≤ (delegatingGroups (lastExpensive I del) (exitOfGroup I own del)
      (numGroups I)).length) :
    let D := delegatingGroups (lastExpensive I del) (exitOfGroup I own del) (numGroups I)
    lastExpensive I del (delegAt D i) < lastExpensive I del (delegAt D j) ∧
      exitOfGroup I own del (delegAt D i) < exitOfGroup I own del (delegAt D j) :=
  C4.claim_4_core _ _ _ i j hi hij hjt
