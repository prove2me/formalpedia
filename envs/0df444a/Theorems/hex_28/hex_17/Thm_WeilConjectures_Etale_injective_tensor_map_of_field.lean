-- Prove2me | Theorems.hex_28.hex_17.Thm_WeilConjectures_Etale_injective_tensor_map_of_field
-- name    : WeilConjectures.Etale.injective_tensor_map_of_field
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:14.868155+00:00
-- url     : https://prove2.me/theorems/28176e0e-888b-529f-83cb-2e552f3bd971
-- title:
--   $B\otimes_RK_s\to B\otimes_RK$ is injective
-- statement:
--   For an $R$-algebra $B$ and fields $K_s\subseteq K$ over $R$, the map $B\otimes_RK_s\to B\otimes_RK$ is injective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct

theorem WeilConjectures.Etale.injective_tensor_map_of_field (R B Ks K : Type) [CommRing R] [CommRing B] [Field Ks]
    [Field K] [Algebra R B] [Algebra R Ks] [Algebra R K] [Algebra Ks K] [IsScalarTower R Ks K] :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R B)
      (IsScalarTower.toAlgHom R Ks K)) := by sorry
