-- Prove2me | Theorems.hex_41.hex_07.Thm_WeilConjectures_Etale_exists_uniformizers_of_ne_zero
-- name    : WeilConjectures.Etale.exists_uniformizers_of_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:27.429167+00:00
-- url     : https://prove2.me/theorems/41071366-2acc-58df-95a8-1b10cf6a7d4b
-- title:
--   Height one primes containing a nonzero element and their uniformizers
-- statement:
--   Let $A$ be a noetherian integrally closed domain and $f\neq0$. The height one primes containing $f$ form a finite set $s$, and for each $\mathfrak p\in s$ there is $\pi\in\mathfrak p$, $\pi\neq0$, with $\mathfrak pA_{\mathfrak p}=\pi A_{\mathfrak p}$ and $\pi\notin\mathfrak q$ for the other $\mathfrak q\in s$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 15.2 (tag 00DS), prime avoidance, p. 29. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 119.7 (tag 00PD), p. 285. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing

theorem WeilConjectures.Etale.exists_uniformizers_of_ne_zero (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (f : A) (hf : f ≠ 0) :
    ∃ s : Finset (Ideal A), (∀ p ∈ s, p.IsPrime ∧ p.height = 1 ∧ f ∈ p) ∧
      (∀ p : Ideal A, p.IsPrime → p.height = 1 → f ∈ p → p ∈ s) ∧
      ∀ p ∈ s, ∃ π : A, π ∈ p ∧ π ≠ 0 ∧ (∀ a ∈ p, ∃ t, t ∉ p ∧ t * a ∈ Ideal.span {π}) ∧
        ∀ q ∈ s, q ≠ p → π ∉ q := by sorry
