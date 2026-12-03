-- Prove2me | Theorems.hex_30.hex_c1.Thm_QSampVerif_exact_binary_pauli_extraction
-- name    : QSampVerif.exact_binary_pauli_extraction
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T22:35:07.430149+00:00
-- url     : https://prove2.me/theorems/30c11909-da35-5b4d-9310-69e910c30aea
-- title:
--   An explicit isometry for exact binary Pauli representations
-- statement:
--   Any pair of exact unitary representations of the binary word group with Pauli commutation signs admits an explicit isometry that makes X translate a computational register and Z act by its binary character, while retaining the multiplicity space.
-- source:
--   Exact X/Z representation step in the extended-Pauli rigidity analysis underlying Holler and Natarajan (arXiv:2609.38060, Section 4) and the remote-state preparation in Section 12 of Chung, Cojocaru, Lee, and Lin.

import Mathlib

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

theorem exact_binary_pauli_extraction {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (X Z : (Fin n → ZMod 2) → Matrix D D ℂ)
    (hX0 : X 0 = 1) (hZ0 : Z 0 = 1)
    (hX : ∀ x y, X (x + y) = X x * X y)
    (hZ : ∀ x y, Z (x + y) = Z x * Z y)
    (hXa : ∀ x, (X x)ᴴ = X x) (hZa : ∀ x, (Z x)ᴴ = Z x)
    (hZX : ∀ z x, Z z * X x = (if z ⬝ᵥ x = 0 then (1 : ℂ) else -1) • (X x * Z z)) :
    ∃ V : Matrix ((Fin n → ZMod 2) × D) D ℂ,
      Vᴴ * V = 1 ∧
      (∀ x (ψ : D → ℂ) y j, V.mulVec ((X x).mulVec ψ) (y, j) = V.mulVec ψ (y + x, j)) ∧
      (∀ z (ψ : D → ℂ) y j, V.mulVec ((Z z).mulVec ψ) (y, j) =
        (if z ⬝ᵥ y = 0 then (1 : ℂ) else -1) * V.mulVec ψ (y, j)) := by sorry

end QSampVerif
