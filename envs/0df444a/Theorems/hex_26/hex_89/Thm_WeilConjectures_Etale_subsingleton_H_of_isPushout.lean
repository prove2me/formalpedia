-- Prove2me | Theorems.hex_26.hex_89.Thm_WeilConjectures_Etale_subsingleton_H_of_isPushout
-- name    : WeilConjectures.Etale.subsingleton_H_of_isPushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:30.701448+00:00
-- url     : https://prove2.me/theorems/26897630-3b2d-5c68-b0ea-6f829ed342fb
-- title:
--   Vanishing transported along a pushout square
-- statement:
--   If $P$ is a pushout of $R\to O$ and $R\to L$ and $H^v(\operatorname{Spec}(O\otimes_RL),\Lambda)$ has at most one element, so does $H^v(\operatorname{Spec}P,\Lambda)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

theorem WeilConjectures.Etale.subsingleton_H_of_isPushout {R O L P : CommRingCat.{0}} (φ : R ⟶ O) (ψ : R ⟶ L)
    (i : O ⟶ P) (j : L ⟶ P) (hP : IsPushout φ ψ i j) (Λ : Ab.{1}) (v : ℕ)
    (hT : letI := φ.hom.toAlgebra; letI := ψ.hom.toAlgebra
      Subsingleton (SmallEtaleCohomology (Spec (.of (O ⊗[R] L)))
        (const (Spec (.of (O ⊗[R] L))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec P) (const (Spec P) Λ) v) := by sorry
