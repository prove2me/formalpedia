-- Prove2me | Theorems.hex_30.hex_ef.Thm_WeilConjectures_Etale_exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one
-- name    : WeilConjectures.Etale.exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T19:39:30.544984+00:00
-- url     : https://prove2.me/theorems/30ef7f44-35e4-5e52-b2e4-00b22de8f585
-- title:
--   Local étale coordinate for a smooth morphism of relative dimension one over an étale base
-- statement:
--   Let $g:U\to V'$ be a smooth morphism of schemes with $V'$ affine, and $h:V'\to S$ an étale morphism such that $h\circ g$ is smooth of relative dimension $1$. Let $y\in U$. Then there are an affine open $D\subseteq V'$ and an affine open $V\subseteq U$ with $y\in V\subseteq g^{-1}(D)$ such that the restriction $g:V\to D$ is surjective, together with an étale ring homomorphism
--   $$P:\Gamma(V',D)[T]\longrightarrow\Gamma(U,V)$$
--   whose restriction to constants is the map $\Gamma(V',D)\to\Gamma(U,V)$ induced by $g$. In other words, near $y$ the morphism $g$ factors through an étale morphism to the affine line over $D$.
-- source:
--   The Stacks Project, Morphisms of Schemes, Tag 054L (Lemma 37.21 of the chapter): a morphism smooth at a point factors, locally, through an étale morphism to affine space. Auxiliary step, of this formalization, in the proof of “Trace clause for smooth curves, with the algebra structure”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Theorem 2.14 and its proof, pp. 363–367. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one {U V' S : Scheme.{0}} (g : U ⟶ V') (h : V' ⟶ S) [IsAffine V'] [Smooth g] [Etale h]
    (h1 : SmoothOfRelativeDimension 1 (g ≫ h)) (y : U) :
    ∃ (D : V'.Opens) (_ : IsAffineOpen D) (V : U.Opens) (_ : IsAffineOpen V) (hVle : V ≤ g ⁻¹ᵁ D),
      y ∈ V ∧ Function.Surjective (g.resLE D V hVle) ∧
      ∃ P : Polynomial Γ(V', D) →+* Γ(U, V), P.Etale ∧ P.comp Polynomial.C = (g.appLE D V hVle).hom := by sorry
