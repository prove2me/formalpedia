-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_error_correction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:03:41.228955+00:00
-- url     : https://prove2.me/submissions/52616725-1823-4691-8255-316416fcf1fb

import Mathlib

theorem solution {k c : ℕ} (M : Fin k → Fin c → ℤ) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ l l' : Fin k, l ≠ l' → d ≤ hammingDist (M l) (M l'))
    (l : Fin k) (v : Fin c → ℤ) (hr : hammingDist (M l) v ≤ (d - 1) / 2) :
    (∀ l' : Fin k, l' ≠ l → hammingDist (M l) v < hammingDist (M l') v) ∧
    (∀ l' : Fin k, (∀ j : Fin k, hammingDist (M l') v ≤ hammingDist (M j) v) → l' = l) := by
  have key : ∀ l' : Fin k, l' ≠ l → hammingDist (M l) v < hammingDist (M l') v := by
    intro l' hne
    have h1 := hd l l' (Ne.symm hne)
    have h2 := hammingDist_triangle (M l) v (M l')
    have h3 : hammingDist v (M l') = hammingDist (M l') v := hammingDist_comm _ _
    omega
  refine ⟨key, fun l' hmin => ?_⟩
  by_contra hne
  have := key l' hne
  have := hmin l
  omega
