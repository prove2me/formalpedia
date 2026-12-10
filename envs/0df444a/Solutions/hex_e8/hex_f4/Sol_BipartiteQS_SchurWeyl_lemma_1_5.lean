-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.lemma_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T17:45:36.605482+00:00
-- url     : https://prove2.me/submissions/7a9e01fd-9819-48a4-a14c-250f10991e14

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
set_option autoImplicit false
open Matrix
open scoped Kronecker

theorem left_entry_aux (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) (a b j : m) (l k : n) :
    ((Matrix.single a b (1:ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * X) (a,l) (j,k) = X (b,l) (j,k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b,l)]
  · simp
  · rintro ⟨t,s⟩ - hne
    simp only [kronecker_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases ht : t = b
    · by_cases hs : s = l
      · exfalso; apply hne; simp [ht, hs]
      · have hs' : ¬ l = s := fun h => hs h.symm
        simp [hs']
    · have ht' : ¬ b = t := fun h => ht h.symm
      simp [ht']
  · intro h; simp at h

theorem right_entry_aux (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) (a b j : m) (l k : n) :
    (X * (Matrix.single a b (1:ℂ) ⊗ₖ (1 : Matrix n n ℂ))) (a,l) (j,k) =
      if b = j then X (a,l) (a,k) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b = j
  · subst hb
    rw [if_pos rfl, Finset.sum_eq_single (a,k)]
    · simp
    · rintro ⟨t,s⟩ - hne
      simp only [kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases ht : t = a
      · by_cases hs : s = k
        · exfalso; apply hne; simp [ht, hs]
        · simp [hs]
      · have ht' : ¬ a = t := fun h => ht h.symm
        simp [ht']
    · intro h; simp at h
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    rintro ⟨t,s⟩ -
    simp only [kronecker_apply, Matrix.single_apply, Matrix.one_apply]
    simp [hb]

theorem solution (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    {X : Matrix (m × n) (m × n) ℂ |
        ∀ A : Matrix m m ℂ, (A ⊗ₖ (1 : Matrix n n ℂ)) * X = X * (A ⊗ₖ (1 : Matrix n n ℂ))} =
      Set.range fun B : Matrix n n ℂ => (1 : Matrix m m ℂ) ⊗ₖ B := by
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro hX
    by_cases hm : Nonempty m
    · obtain ⟨a0⟩ := hm
      have key : ∀ (a b j : m) (l k : n),
          X (b, l) (j, k) = if b = j then X (a, l) (a, k) else 0 := by
        intro a b j l k
        have h := congrFun (congrFun (hX (Matrix.single a b (1 : ℂ))) (a, l)) (j, k)
        rw [left_entry_aux, right_entry_aux] at h
        exact h
      refine ⟨Matrix.of (fun u v => X (a0, u) (a0, v)), ?_⟩
      ext ⟨p,u⟩ ⟨q,v⟩
      show ((1 : Matrix m m ℂ) ⊗ₖ (Matrix.of (fun u v => X (a0, u) (a0, v)))) (p,u) (q,v) = X (p,u) (q,v)
      rw [kronecker_apply]
      simp only [Matrix.one_apply, Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq
        have h := key a0 p p u v
        rw [if_pos rfl] at h
        simp [h]
      · have h := key a0 p q u v
        rw [if_neg hpq] at h
        simp [hpq, h]
    · haveI : IsEmpty m := not_nonempty_iff.mp hm
      refine ⟨0, ?_⟩
      funext ⟨p, _⟩ _
      exact (IsEmpty.false p).elim
  · rintro ⟨B, rfl⟩ A
    have h1 : (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B)
        = (A * 1) ⊗ₖ (1 * B) := (mul_kronecker_mul A 1 1 B).symm
    have h2 : ((1 : Matrix m m ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ))
        = (1 * A) ⊗ₖ (B * 1) := (mul_kronecker_mul 1 A B 1).symm
    rw [h1, h2]; simp
