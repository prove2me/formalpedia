-- Prove2me | Theorems.hex_2a.hex_52.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_spec_finite_factor
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_spec_finite_factor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:20.132589+00:00
-- url     : https://prove2.me/theorems/2a528f72-2e0b-58ed-b62c-5f85968e3db4
-- title:
--   Zariski's main theorem for étale maps to an affine scheme
-- statement:
--   For $B$ of finite type over a field and $\tau:T\to\operatorname{Spec}B$ étale, separated and quasi-compact with $T$ reduced, $\tau$ factors as an open immersion into $\operatorname{Spec}C$ followed by a finite $\operatorname{Spec}C\to\operatorname{Spec}B$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.FundSucc.exists_spec_finite_factor (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] {T : Scheme.{0}} [IsReduced T] (τ : T ⟶ Spec (.of B)) [Etale τ]
    [IsSeparated τ] [QuasiCompact τ] :
    ∃ (C : Type) (_ : CommRing C) (ψ : B →+* C) (_ : ψ.Finite) (ι : T ⟶ Spec (.of C)),
      IsOpenImmersion ι ∧ ι ≫ Spec.map (CommRingCat.ofHom ψ) = τ := by sorry
