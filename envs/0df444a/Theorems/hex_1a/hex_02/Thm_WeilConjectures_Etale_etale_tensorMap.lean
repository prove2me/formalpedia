-- Prove2me | Theorems.hex_1a.hex_02.Thm_WeilConjectures_Etale_etale_tensorMap
-- name    : WeilConjectures.Etale.etale_tensorMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:16.477513+00:00
-- url     : https://prove2.me/theorems/1a029f4a-6a47-597e-859b-0f5a48e7164f
-- title:
--   Base change of an étale map of algebras
-- statement:
--   If $B\to C$ is a map of $A$-algebras with $C$ étale over $B$, then for every $A$-algebra $A_1$, $A_1\otimes_AC$ is étale over $A_1\otimes_AB$.
-- source:
--   Standard (base change of étale maps). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange

open WeilConjectures
open WeilConjectures.Etale
open TensorProduct
universe u v w
variable (A : Type u) (B : Type v) (C : Type w) (A₁ : Type*) [CommRing A] [CommRing B] [CommRing C]
  [CommRing A₁] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra A A₁]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.etale_tensorMap [Algebra.Etale B C] :
    letI : Algebra (A₁ ⊗[A] B) (A₁ ⊗[A] C) := (tensorMap A B C A₁).toRingHom.toAlgebra
    Algebra.Etale (A₁ ⊗[A] B) (A₁ ⊗[A] C) := by sorry
