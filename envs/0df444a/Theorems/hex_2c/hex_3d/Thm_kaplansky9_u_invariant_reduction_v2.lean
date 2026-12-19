-- Prove2me | Theorems.hex_2c.hex_3d.Thm_kaplansky9_u_invariant_reduction_v2
-- name    : kaplansky9_u_invariant_reduction_v2
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-19T13:39:13.934852+00:00
-- url     : https://prove2.me/theorems/2c3d99ac-8bb0-5adb-b578-34a125cc99ee
-- title:
--   Two-obstruction reduction for Kaplansky u-invariant 9 (Izhboldin)
-- statement:
--   Reduces the existence of a field of u-invariant 9 to a countable seed subfield and an affine quadric extension step avoiding 4-fold Pfister similarities and quaternion matrix models of the even Clifford algebra.

import Mathlib

namespace QuadraticMap
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {Q : QuadraticForm F M}
theorem Anisotropic.radical_eq_bot (hQ : Q.Anisotropic) : Q.radical = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun m hm ↦ hQ m (mem_radical_iff'.mp hm).1
theorem Anisotropic.nondegenerate [NeZero (2 : F)] (hQ : Q.Anisotropic) : Q.Nondegenerate := by
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  exact nondegenerate_iff_radical_eq_bot.mpr hQ.radical_eq_bot
end QuadraticMap
namespace QuadraticForm
variable (F : Type*) [Field F]
def anisotropicDims : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}
variable {F}
theorem mem_anisotropicDims_iff [NeZero (2 : F)] {n : ℕ} :
    n ∈ anisotropicDims F ↔ ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic :=
  ⟨fun ⟨Q, hQ, _⟩ ↦ ⟨Q, hQ⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ, hQ.nondegenerate⟩⟩
end QuadraticForm
namespace KaplanskyUInvariant
def IsUInvariant (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (QuadraticForm.anisotropicDims F) n
end KaplanskyUInvariant

def H1 : Prop :=
  ∃ (K : Subfield ℂ) (_ : Countable K) (a : Fin 9 → K),
    (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))


def H2 : Prop :=
  let P (K : Subfield ℂ) (a : Fin 9 → K) : Prop :=
    (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))
  ∀ (K : Subfield ℂ) [Countable K] (a : Fin 9 → K), P K a →
    ∀ b : Fin 9 → K, (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) = 0 → x = 0) →
      (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) ≠ 1) →
      ∃ (E : Subfield ℂ) (_ : Countable E) (h : K ≤ E),
        P E (Subfield.inclusion h ∘ a) ∧
        ∃ y : Fin 9 → E, (∑ i, Subfield.inclusion h (b i) * y i ^ 2) = 1

theorem kaplansky9_u_invariant_reduction_v2 : H1 → H2 → KaplanskyUInvariant.IsUInvariant 9 := by sorry
