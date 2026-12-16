-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a333874
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:52.91471+00:00
-- url     : https://prove2.me/submissions/c739137b-0db3-470a-a037-faba20a04dbc

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_93.hex_4c.Def_Sublemma_Defs_oeis_a333874

set_option autoImplicit false

open Sublemma.Defs.oeis_a333874
open Problem

private theorem f_of_factors (n : ℕ) (l : List ℕ) (hp : l.prod = n) (hs : ∀ p ∈ l, p.Prime) :
    f n = ∏ p ∈ l.toFinset, (p - 1) := by
  have h : n.primeFactors = l.toFinset :=
    (List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hp hs)).symm
  rw [f, h]

theorem solution : ¬ (∀ k : ℕ, 1 < k → f k = f (k + 1) → 12 ∣ f k) := by
  intro h
  have hs : f 232158949 = f 232158950 ∧ ¬ 12 ∣ f 232158949 := by
    rw [f_of_factors 232158949 [11, 11, 29, 66161] (by norm_num) (by simp; norm_num),
      f_of_factors 232158950 [2, 5, 5, 401, 11579] (by norm_num) (by simp; norm_num)]
    decide +kernel
  exact hs.2 (h 232158949 (by norm_num) hs.1)
