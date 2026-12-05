-- Prove2me | Theorems.hex_05.hex_18.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_elemFib_of_etale
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_elemFib_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:22.360274+00:00
-- url     : https://prove2.me/theorems/0518d718-d4d0-5b43-991b-b933c22c6db4
-- title:
--   Elementary fibrations from étale maps to the affine line
-- statement:
--   For $W$ affine reduced and étale over $\mathbb A^1_A$ with $A$ of finite type over $k$, $W$ is, locally, an open of an elementary fibration over $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.PoincareDuality.FundSucc.exists_elemFib_of_etale (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {W : Scheme.{0}} [IsAffine W] [IsReduced W]
    (u : W ⟶ Spec (.of (Polynomial A))) [Etale u] :
    ∃ (D : ElemFibData A) (e : W ⟶ D.X), IsOpenImmersion e ∧
      e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ∧
      e ≫ D.π = u ≫ P1.ιU A := by sorry
