-- Prove2me | Theorems.hex_0b.hex_a5.Thm_WeilConjectures_Etale_B7_liftsPoints_of_injective
-- name    : WeilConjectures.Etale.B7.liftsPoints_of_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:48.776276+00:00
-- url     : https://prove2.me/theorems/0ba5b0d6-f618-5875-8655-b9bc81d6c29d
-- title:
--   Integral injective ring maps lift geometric points
-- statement:
--   Let $B\to C$ be an injective ring map making $C$ integral over $B$. Then every ring map $B\to\Omega$ to an algebraically closed field extends to a ring map $C\to\Omega$ (the property `LiftsPoints B C`).
-- source:
--   Lying over and going up for integral extensions; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.B7.liftsPoints_of_injective {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [Algebra.IsIntegral B C] (hinj : Function.Injective (algebraMap B C)) : LiftsPoints B C := by sorry
