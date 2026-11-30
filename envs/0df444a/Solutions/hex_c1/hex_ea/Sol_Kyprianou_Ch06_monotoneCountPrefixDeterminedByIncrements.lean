-- Prove2me | solution 1 for Kyprianou.Ch06.monotoneCountPrefixDeterminedByIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:24.308221+00:00
-- url     : https://prove2.me/submissions/2a0b8fd1-8a84-4345-8590-4d91f2fce989

import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false

/-- For monotone counts starting at zero, successive differences determine every prefix. -/
theorem solution (k : Nat) (a b : Fin (k+1) → Nat)
    (ha : Monotone a) (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∀ i : Fin k, a i.succ - a i.castSucc = b i.succ - b i.castSucc) ↔
      ∀ i : Fin (k+1), a i = b i := by
  constructor
  · intro h
    intro i
    induction i using Fin.induction with
    | zero => rw [ha0,hb0]
    | succ j ih =>
      have h1 := ha (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega)
      have h2 := hb (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega)
      have h3 := h j
      omega
  · intro h i
    rw [h i.succ, h i.castSucc]
