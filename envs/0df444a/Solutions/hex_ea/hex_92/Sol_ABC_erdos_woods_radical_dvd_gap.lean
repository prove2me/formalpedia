-- Prove2me | solution 1 for ABC.erdos_woods_radical_dvd_gap
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:21:10.13276+00:00
-- url     : https://prove2.me/submissions/8fe5845f-9c37-4a96-b969-677a015c3dc8

import Mathlib

set_option autoImplicit false

theorem solution (k d a : ℕ)
    (h : ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))) :
    ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p → p ∣ a + (i : ℕ) → p ∣ d := by
  intro i p hp hpdiv
  have hp' : p ∣ a + d + (i : ℕ) := (h i p hp).mp hpdiv
  have hsub : p ∣ (a + d + (i : ℕ)) - (a + (i : ℕ)) := Nat.dvd_sub hp' hpdiv
  have heq : (a + d + (i : ℕ)) - (a + (i : ℕ)) = d := by omega
  simpa [heq] using hsub
