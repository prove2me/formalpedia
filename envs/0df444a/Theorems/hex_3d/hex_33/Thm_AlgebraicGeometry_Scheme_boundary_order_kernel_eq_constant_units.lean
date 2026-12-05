-- Prove2me | Theorems.hex_3d.hex_33.Thm_AlgebraicGeometry_Scheme_boundary_order_kernel_eq_constant_units
-- name    : AlgebraicGeometry.Scheme.boundary_order_kernel_eq_constant_units
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:18.864157+00:00
-- url     : https://prove2.me/theorems/3d333567-bc59-59b4-ae77-e24e5fc9852a
-- title:
--   A unit with no zeros or poles along the boundary is constant
-- statement:
--   Let $k$ be algebraically closed, $X$ a noetherian integral scheme with integrally closed local rings, proper over $k$, and $U\subseteq X$ a nonempty open. For a unit $f\in\Gamma(U,\mathcal O_X)^\times$, the following are equivalent:
--
--   - $\operatorname{ord}_z(f)=0$ for every generic point $z$ of $X\setminus U$ with $\dim\mathcal O_{X,z}=1$;
--   - $f$ is the image of a unit of $k$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 04L4) and its proof, p. 51–52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Opposite

theorem AlgebraicGeometry.Scheme.boundary_order_kernel_eq_constant_units
    (k : Type u) [hField : Field k] [hAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (c : X ⟶ Spec (CommRingCat.of k)) [hProper : IsProper c]
    (U : X.Opens) [hNonempty : Nonempty U] :
    let ρ : k →+* Γ(X, U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop ≫
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    ∀ f : Γ(X, U)ˣ,
      (∀ z : ↥((U : Set X)ᶜ), z ∈ genericPoints ↥((U : Set X)ᶜ) →
        ringKrullDim (X.presheaf.stalk z.1) = 1 →
        X.ord (X.germToFunctionField U (f : Γ(X, U))) z.1 = 0) ↔
      ∃ a : kˣ, Units.map ρ.toMonoidHom a = f := by sorry
