-- Prove2me | Theorems.hex_38.hex_39.Thm_WeilConjectures_Etale_mem_minimalPrimes_of_comap_eq_bot
-- name    : WeilConjectures.Etale.mem_minimalPrimes_of_comap_eq_bot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:57.024054+00:00
-- url     : https://prove2.me/theorems/3839093d-e226-58b3-b231-33d464204027
-- title:
--   Primes over zero in an integral extension of a domain are minimal
-- statement:
--   Let $E$ be a domain and $T$ integral over $E$. A prime of $T$ contracting to $0$ is a minimal prime of $T$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.20 (tag 00GT), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial

theorem WeilConjectures.Etale.mem_minimalPrimes_of_comap_eq_bot {E T : Type} [CommRing E] [IsDomain E] [CommRing T]
    [Algebra E T] [Algebra.IsIntegral E T] (P : Ideal T) [P.IsPrime]
    (hP : P.comap (algebraMap E T) = ⊥) : P ∈ minimalPrimes T := by sorry
