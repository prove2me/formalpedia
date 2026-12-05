-- Prove2me | Theorems.hex_0b.hex_17.Thm_AlgebraicGeometry_affine_projective_closure_normalization
-- name    : AlgebraicGeometry.affine_projective_closure_normalization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:24.860861+00:00
-- url     : https://prove2.me/theorems/0b177f4c-e32a-54ab-ab83-afcc76822b17
-- title:
--   The normalization of the projective closure of an affine variety
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral affine scheme of finite type over $k$. There are $n$, a closed immersion $e:X\to\mathbb A^n_k$ over $k$ and the open immersion $\mathbb A^n_k\to\mathbb P^n_k$ onto the basic open $D_+(T_n)$ such that, with $Z$ the scheme-theoretic image of $X$ in $\mathbb P^n_k$ and $\nu:Z^\nu\to Z$ the normalization: $X\to Z$ is an open immersion, $Z\to\mathbb P^n_k$ is a closed immersion with image the closure of $X$, $\nu$ is finite, dominant and surjective, $Z^\nu$ is integral with integrally closed local rings, and $Z^\nu$ is proper over $k$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Section 55 (Normalization), p. 141–145. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.affine_projective_closure_normalization
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [hXint : IsIntegral X] [hXaffine : IsAffine X]
    [hf : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
      (hZint : IsIntegral (e ≫ chart).image)
      (hZqs : QuasiSeparatedSpace (e ≫ chart).image),
      letI instZint : IsIntegral (e ≫ chart).image := hZint
      letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
      let Z := (e ≫ chart).image
      let η := Z.fromSpecStalk (genericPoint Z)
      IsOpenImmersion chart ∧
      Set.range chart =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (MvPolynomial.X (Fin.last n)) : Set
            (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))) ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      IsOpenImmersion (e ≫ chart).toImage ∧
      IsClosedImmersion (e ≫ chart).imageι ∧
      Set.range (e ≫ chart).imageι = closure (Set.range (e ≫ chart)) ∧
      IsFinite η.fromNormalization ∧ IsDominant η.fromNormalization ∧
      Surjective η.fromNormalization ∧ IsIntegral η.normalization ∧
      (∀ x : η.normalization, IsIntegrallyClosed (η.normalization.presheaf.stalk x)) ∧
      IsProper (η.fromNormalization ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n) := by sorry
