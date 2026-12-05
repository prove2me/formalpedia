-- Prove2me | Theorems.hex_3b.hex_2a.Thm_WeilConjectures_Etale_exists_finite_model_of_etale_affine
-- name    : WeilConjectures.Etale.exists_finite_model_of_etale_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:24.785914+00:00
-- url     : https://prove2.me/theorems/3b2a95a5-3f74-59cc-8e60-9d5fb467a40e
-- title:
--   An étale affine scheme has a model with finite compactification
-- statement:
--   Let $X$ be affine and $u:X\to\operatorname{Spec}R$ étale. There is a model of $u$ (an open immersion $j:X\to P$ and a proper $p:P\to\operatorname{Spec}R$ with $p\circ j=u$) in which $p$ is finite.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 57.1 (tag 03GT), algebraic version of Zariski's Main Theorem, p. 150. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.exists_finite_model_of_etale_affine {R : CommRingCat.{0}}
    {X : Scheme.{0}} [IsAffine X] (u : X ⟶ Spec R) [Etale u] :
    ∃ c : WeilConjectures.PoincareDuality.TraceFK.Model u, IsFinite c.p := by sorry
