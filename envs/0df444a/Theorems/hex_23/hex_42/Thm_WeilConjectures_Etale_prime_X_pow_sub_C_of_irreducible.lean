-- Prove2me | Theorems.hex_23.hex_42.Thm_WeilConjectures_Etale_prime_X_pow_sub_C_of_irreducible
-- name    : WeilConjectures.Etale.prime_X_pow_sub_C_of_irreducible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:07.53286+00:00
-- url     : https://prove2.me/theorems/2342e029-d739-52d6-8f7a-6bb6a3c1d578
-- title:
--   $X^e-\pi$ is prime over a discrete valuation ring
-- statement:
--   Let $A$ be a discrete valuation ring, $\pi$ a uniformizer and $e>0$. Then $X^e-\pi$ is a prime element of $A[X]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)
include hπ he

theorem WeilConjectures.Etale.prime_X_pow_sub_C_of_irreducible : Prime (X ^ e - C π : A[X]) := by sorry
