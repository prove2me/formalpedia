-- Prove2me | Theorems.hex_02.hex_eb.Thm_Polynomial_isDomain_and_isIntegrallyClosed_of_base
-- name    : Polynomial.isDomain_and_isIntegrallyClosed_of_base
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:22.247315+00:00
-- url     : https://prove2.me/theorems/02ebde95-abdb-5d8a-8110-4003c212f63d
-- title:
--   $R[t]$ is a normal domain
-- statement:
--   If $R$ is an integrally closed domain, so is $R[t]$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.8 (tag 030A), p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem Polynomial.isDomain_and_isIntegrallyClosed_of_base
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsDomain (Polynomial R) ∧ IsIntegrallyClosed (Polynomial R) := by sorry
