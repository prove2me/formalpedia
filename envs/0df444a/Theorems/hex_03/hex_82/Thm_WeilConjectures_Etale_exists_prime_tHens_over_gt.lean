-- Prove2me | Theorems.hex_03.hex_82.Thm_WeilConjectures_Etale_exists_prime_tHens_over_gt
-- name    : WeilConjectures.Etale.exists_prime_tHens_over_gt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.655341+00:00
-- url     : https://prove2.me/theorems/0382100a-02fc-5f2d-a6a2-e9d91057f4db
-- title:
--   $\mathfrak pA\{t\}$ is not maximal among primes over $\mathfrak p$
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Let $(A,I)$ be henselian with $I\neq A$ and $\mathfrak p\subseteq I$ prime. There is a prime $Q_0$ of $A\{t\}$ over $\mathfrak p$ strictly containing $\mathfrak pA\{t\}$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 ($A\{t\}/\mathfrak pA\{t\}=(A/\mathfrak p)\{t\}$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_prime_tHens_over_gt (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I]
    (hI : I ≠ ⊤) (p : Ideal A) [p.IsPrime] (hpI : p ≤ I) :
    ∃ Q₀ : Ideal (THens A I), Q₀.IsPrime ∧ Q₀.comap (tBase A I) = p ∧
      p.map (tBase A I) < Q₀ := by sorry
