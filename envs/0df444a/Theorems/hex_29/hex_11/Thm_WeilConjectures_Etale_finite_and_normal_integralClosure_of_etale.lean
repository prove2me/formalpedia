-- Prove2me | Theorems.hex_29.hex_11.Thm_WeilConjectures_Etale_finite_and_normal_integralClosure_of_etale
-- name    : WeilConjectures.Etale.finite_and_normal_integralClosure_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:31.983967+00:00
-- url     : https://prove2.me/theorems/29113779-6b94-57b4-a77f-6f99c5bb2309
-- title:
--   The integral closure in an étale algebra over the fraction field is finite and normal
-- statement:
--   Let $R$ be a noetherian integrally closed domain with fraction field $K$ and $F$ an étale $K$-algebra. The integral closure $B$ of $R$ in $F$ is finite over $R$, and its localizations at primes are integrally closed domains.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemmas 37.12 (tag 034M), 37.13 (tag 037C) and 37.16 (tag 030C), p. 83. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.finite_and_normal_integralClosure_of_etale
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {F : Type*} [CommRing F] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
    [Algebra.Etale K F] :
    Module.Finite R (integralClosure R F) ∧
      ∀ (Q : Ideal (integralClosure R F)) [Q.IsPrime],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by sorry
