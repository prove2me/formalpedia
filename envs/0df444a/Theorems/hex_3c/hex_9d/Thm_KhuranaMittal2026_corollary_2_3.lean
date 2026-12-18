-- Prove2me | Theorems.hex_3c.hex_9d.Thm_KhuranaMittal2026_corollary_2_3
-- name    : KhuranaMittal2026.corollary_2_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:26:23.97399+00:00
-- url     : https://prove2.me/theorems/3c9d98fa-5164-5d93-b5ad-43d6a7de7108
-- title:
--   Corollary 2.3 (abstract form): a UFD A ⊇ F[x, y] with stable range one whose units are killed by ∂/∂x and ∂/∂y
-- statement:
--   For every field F there are a UFD A with stable range one, an injective map F[x, y] -> A, the fraction field K of A, and derivations δ1, δ2 : A -> K vanishing on units with δ1 x = 1, δ2 x = 0, δ1 y = 0, δ2 y = 1 (the paper: A = S(F[x, y]), δ1, δ2 the partial derivatives).
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Construction 2.2 and Corollary 2.3

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem corollary_2_3 (F : Type) [Field F] :
    ∃ (A K : Type) (_ : CommRing A) (_ : IsDomain A) (_ : UniqueFactorizationMonoid A)
      (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K) (φ : MvPolynomial (Fin 2) F →+* A)
      (δ₁ δ₂ : Derivation ℤ A K),
      Function.Injective φ ∧ StableRangeOne A ∧ (∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) ∧
      δ₁ (φ (MvPolynomial.X 0)) = 1 ∧ δ₂ (φ (MvPolynomial.X 0)) = 0 ∧
      δ₁ (φ (MvPolynomial.X 1)) = 0 ∧ δ₂ (φ (MvPolynomial.X 1)) = 1 := by
  sorry

end KhuranaMittal2026
