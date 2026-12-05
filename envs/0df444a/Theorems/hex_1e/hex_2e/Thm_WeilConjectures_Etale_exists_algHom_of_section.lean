-- Prove2me | Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section
-- name    : WeilConjectures.Etale.exists_algHom_of_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:00.591846+00:00
-- url     : https://prove2.me/theorems/1e2e7dbc-1df8-5439-b837-92c387490ed2
-- title:
--   A section of $\operatorname{Spec}A\to\operatorname{Spec}K$ is a $K$-point
-- statement:
--   Let $K$ be a field, $A$ a $K$-algebra and $x:\operatorname{Spec}K\to\operatorname{Spec}A$ a section of the structure map. Then $x=\operatorname{Spec}\varphi$ for a $K$-algebra map $\varphi:A\to K$.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.6.4 (tag 01I1), p. 9. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_algHom_of_section {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (x : Spec (.of K) ⟶ Spec (.of A))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = 𝟙 _) :
    ∃ φ : A →ₐ[K] K, x = Spec.map (CommRingCat.ofHom φ.toRingHom) := by sorry
