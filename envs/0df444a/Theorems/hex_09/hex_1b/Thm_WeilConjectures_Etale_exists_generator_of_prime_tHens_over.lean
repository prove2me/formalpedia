-- Prove2me | Theorems.hex_09.hex_1b.Thm_WeilConjectures_Etale_exists_generator_of_prime_tHens_over
-- name    : WeilConjectures.Etale.exists_generator_of_prime_tHens_over
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:30.501816+00:00
-- url     : https://prove2.me/theorems/091b1186-a89c-5744-aeea-4c178df9d1bb
-- title:
--   Primes of $A\{t\}$ over $\mathfrak p$ other than $\mathfrak pA\{t\}$
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Assume $\mathfrak pA\{t\}$ is prime, and let $Q\neq\mathfrak pA\{t\}$ be a prime of $A\{t\}$ over $\mathfrak p$. There is $g\in Q$ such that every $y\in Q$ satisfies $uy\in\mathfrak pA\{t\}+(g)$ for some $u\notin Q$, and $Q$ is maximal among primes over $\mathfrak p$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemmas 46.12 (tag 0AH1) and 46.13 (tag 07QQ), p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_generator_of_prime_tHens_over (A : Type) [CommRing A] (I : Ideal A)
    (p : Ideal A) [p.IsPrime] (hP : (p.map (tBase A I)).IsPrime)
    (Q : Ideal (THens A I)) [Q.IsPrime] (hQ : Q.comap (tBase A I) = p)
    (hne : Q ≠ p.map (tBase A I)) :
    ∃ g ∈ Q, (∀ y ∈ Q, ∃ u, u ∉ Q ∧ u * y ∈ p.map (tBase A I) ⊔ Ideal.span {g}) ∧
      ∀ (Q' : Ideal (THens A I)) [Q'.IsPrime], Q ≤ Q' → Q'.comap (tBase A I) = p → Q' = Q := by sorry
