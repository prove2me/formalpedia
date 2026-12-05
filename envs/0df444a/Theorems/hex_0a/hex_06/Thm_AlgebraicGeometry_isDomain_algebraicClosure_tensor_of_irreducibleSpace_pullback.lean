-- Prove2me | Theorems.hex_0a.hex_06.Thm_AlgebraicGeometry_isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback
-- name    : AlgebraicGeometry.isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:04:58.471605+00:00
-- url     : https://prove2.me/theorems/0a060efe-72b2-5bf0-a641-03429c00053d
-- title:
--   Geometric integrality of sections over an affine open
-- statement:
--   Let $R$ be a domain with fraction field $K$, $f:X\to\operatorname{Spec}R$ smooth with $X\times_R\bar K$ irreducible, and $W\subseteq X$ a nonempty affine open (with its $R$-algebra structure). Then $\bar K\otimes_R\Gamma(W,\mathcal O_X)$ is a domain.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 25.4 (tag 056T), p. 46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (hirr : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R)))))))
    (W : X.Opens) (hW : IsAffineOpen W) (hWne : (W : Set X).Nonempty)
    [Algebra R Γ(X, W)]
    (halg : algebraMap R Γ(X, W) = (f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) :
    IsDomain (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) := by sorry
