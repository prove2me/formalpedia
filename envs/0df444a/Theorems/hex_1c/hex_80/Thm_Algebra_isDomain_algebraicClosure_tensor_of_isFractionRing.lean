-- Prove2me | Theorems.hex_1c.hex_80.Thm_Algebra_isDomain_algebraicClosure_tensor_of_isFractionRing
-- name    : Algebra.isDomain_algebraicClosure_tensor_of_isFractionRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:09.148225+00:00
-- url     : https://prove2.me/theorems/1c801446-c14f-4beb-8781-8f797002f41c
-- title:
--   Geometric integrality passes to the fraction field
-- statement:
--   Let $A\subseteq B$ be domains, $L=\operatorname{Frac}B$ and $K=\operatorname{Frac}A$. If $\bar K\otimes_AB$ is a domain, then $\bar K\otimes_KL$ is a domain.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open TensorProduct

theorem Algebra.isDomain_algebraicClosure_tensor_of_isFractionRing
    {A B L : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    IsDomain (AlgebraicClosure (FractionRing A) ⊗[FractionRing A] L) := by sorry
