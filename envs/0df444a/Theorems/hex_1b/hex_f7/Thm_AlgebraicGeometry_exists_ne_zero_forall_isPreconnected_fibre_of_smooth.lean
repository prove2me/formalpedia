-- Prove2me | Theorems.hex_1b.hex_f7.Thm_AlgebraicGeometry_exists_ne_zero_forall_isPreconnected_fibre_of_smooth
-- name    : AlgebraicGeometry.exists_ne_zero_forall_isPreconnected_fibre_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:34.059094+00:00
-- url     : https://prove2.me/theorems/1bf779b5-5da8-5076-9165-45cd695aab9c
-- title:
--   Connected fibres over a dense open from geometric irreducibility of the generic fibre
-- statement:
--   Let $R$ be a noetherian domain with fraction field $K$ and $f:X\to\operatorname{Spec}R$ smooth and quasi-compact with $X\times_R\bar K$ irreducible. There is $a\neq0$ in $R$ such that the fibre $f^{-1}(\mathfrak p)$ is preconnected for every prime $\mathfrak p\not\ni a$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 27.5 (tag 0559), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.exists_ne_zero_forall_isPreconnected_fibre_of_smooth
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [QuasiCompact f]
    (hirr : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R))))))) :
    ∃ a : R, a ≠ 0 ∧ ∀ p : PrimeSpectrum R, a ∉ p.asIdeal → _root_.IsPreconnected (f ⁻¹' {p}) := by sorry
