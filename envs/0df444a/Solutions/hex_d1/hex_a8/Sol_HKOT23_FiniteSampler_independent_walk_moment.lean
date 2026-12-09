-- Prove2me | solution 1 for HKOT23.FiniteSampler.independent_walk_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:29:28.095484+00:00
-- url     : https://prove2.me/submissions/9cc7c404-823f-4f71-8496-f6f08d86dd5d

import Mathlib

set_option autoImplicit false
set_option linter.all false

open scoped BigOperators

theorem solution {S R : Type*} [Fintype S] [Nonempty S] [Semiring R] [Module ℚ≥0 R]
    [IsScalarTower ℚ≥0 R R] [SMulCommClass ℚ≥0 R R]
    (G : S → R) (L : ℕ) :
    (𝔼 r : Fin L → S, (List.ofFn (fun j => G (r j))).reverse.prod) =
      (𝔼 s, G s)^L := by
  induction L with
  | zero =>
    simp [Fintype.expect_one]
  | succ L ih =>
    let e := Fin.consEquiv (fun _ : Fin (L+1) => S)
    have h :
        (𝔼 r : Fin (L+1) → S, (List.ofFn (fun j => G (r j))).reverse.prod) =
          𝔼 v : S × (Fin L → S), (List.ofFn (fun j : Fin L => G (v.2 j))).reverse.prod * G v.1 := by
      apply Finset.expect_equiv e.symm (by simp)
      intro r _
      rw [List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      rfl
    rw [h,← show (Finset.univ (α := S)) ×ˢ (Finset.univ (α := Fin L → S)) =
      (Finset.univ : Finset (S × (Fin L → S))) by simp,Finset.expect_product]
    simp_rw [← Finset.expect_mul,ih]
    rw [← Finset.mul_expect,pow_succ]
