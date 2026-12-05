-- Prove2me | Theorems.hex_0c.hex_c4.Thm_IntermediateField_exists_aeval_div_of_adjoin_range_eq_top
-- name    : IntermediateField.exists_aeval_div_of_adjoin_range_eq_top
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:18.18103+00:00
-- url     : https://prove2.me/theorems/0cc4366e-f051-5502-882d-bb8c837a883d
-- title:
--   Elements of a finitely generated field as quotients of polynomials
-- statement:
--   Let $A$ be a domain with fraction field $K$ and $L=K(x_1,\dots,x_n)$. Every $\ell\in L$ can be written $\ell\,v(x)=u(x)$ with $u,v\in A[X_1,\dots,X_n]$ and $v(x)\neq0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem IntermediateField.exists_aeval_div_of_adjoin_range_eq_top
    {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] {n : ℕ} (x : Fin n → L)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (ℓ : L) :
    ∃ u v : MvPolynomial (Fin n) A, MvPolynomial.aeval x v ≠ 0 ∧
      ℓ * MvPolynomial.aeval x v = MvPolynomial.aeval x u := by sorry
