-- Prove2me | Theorems.hex_41.hex_10.Thm_UpperTheory_galois_equivariant_tensor_descent_of_prime_power_units
-- name    : UpperTheory.galois_equivariant_tensor_descent_of_prime_power_units
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:38.553067+00:00
-- url     : https://prove2.me/theorems/41108ca7-6760-44c6-b2c1-bed594e6c75c
-- title:
--   Upper Theory: galois equivariant tensor descent of prime power units
-- statement:
--   The Upper Theory construction uses the galois equivariant tensor descent of prime power units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/GaloisEquivariantTensorDescentOfPrimePowerUnits.lean#L164-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/GaloisEquivariantTensorDescentOfPrimePowerUnits.lean#L164-L209

import Mathlib
import Definitions.hex_91.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisEquivariantTensorDescentOfPrimePowerUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
universe u₁ u₂ u₃ u₄ u₅ u₆

theorem UpperTheory.galois_equivariant_tensor_descent_of_prime_power_units :
    ∀ (l : ℕ) {W A C Γ : Type} {L : Type 1} [CommRing W] [IsDomain W] [CommRing A] [Algebra W A] [CommRing C]
        [AddCommGroup L] [Module W L] (c : A →+* C) (t : A) (σA : Γ → A →+* A) (σC : Γ → C →+* C) (χ : Γ → A)
        (T : Γ → (A ⊗[W] L →+ A ⊗[W] L)) (z : A ⊗[W] L) (s : ℕ),
        (∀ y : W, y ≠ 0 → ∃ (m : ℕ) (b : W), y = (l : W) ^ m * b ∧ IsUnit b) →
        IsUnit (l : C) → IsUnit (c t) →
        (∀ x : C, ∃ (r : ℕ) (a : A), c t ^ r * x = c a) →
        (∀ a : A, c a = 0 → ∃ r : ℕ, t ^ r * a = 0) →
        (∀ g a, σC g (c a) = c (σA g a)) →
        (∀ g (w : W), σA g (algebraMap W A w) = algebraMap W A w) →
        (∀ g, σA g t = χ g * t) →
        (∀ g (a : A) (y : L), T g (a ⊗ₜ[W] y) = σA g a ⊗ₜ[W] y) →
        (∀ x : C, (∀ g, σC g x = x) → ∃ (a : ℕ) (w : W), (l : C) ^ a * x = c (algebraMap W A w)) →
        (∀ g, ∃ a b : ℕ, ((l : A) ^ a * t ^ b) • T g z = ((l : A) ^ a * t ^ b * χ g ^ s) • z) →
        ∃ (a b : ℕ) (y : L), ((l : A) ^ a * t ^ b) • z = (t ^ (b + s)) • ((1 : A) ⊗ₜ[W] y) := by sorry
