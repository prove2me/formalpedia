-- Prove2me | solution 2 for gpy_mem_diffPrimeFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:44.40871+00:00
-- url     : https://prove2.me/submissions/ad1bec01-22ae-45aa-9bf9-61a96d044c3f

import Mathlib
open Classical
theorem solution {k : ℕ} {h : Fin k → ℕ} {i : Fin k}
    {p : ℕ} :
    p ∈ (Finset.univ.filter (fun j : Fin k => j ≠ i)).biUnion
        (fun j => (Int.natAbs ((h i : ℤ) - (h j : ℤ))).primeFactors) ↔
      ∃ j, j ≠ i ∧ p ∈ (Int.natAbs ((h i : ℤ) - (h j : ℤ))).primeFactors := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
