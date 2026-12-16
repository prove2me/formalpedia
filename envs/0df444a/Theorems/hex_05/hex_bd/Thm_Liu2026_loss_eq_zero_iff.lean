-- Prove2me | Theorems.hex_05.hex_bd.Thm_Liu2026_loss_eq_zero_iff
-- name    : Liu2026.loss_eq_zero_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:01:46.332037+00:00
-- url     : https://prove2.me/theorems/05bdcc5e-9ecc-5d81-8698-69406d3dd242
-- title:
--   f(Q) = 0 exactly when every compression is a real scalar
-- statement:
--   For Hermitian A_j, loss A Q = 0 if and only if Q^H A_j Q = lambda_j I with lambda_j real for every j.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 3, after equation (3)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem loss_eq_zero_iff (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (Q : Matrix (Fin n) (Fin 2) ℂ) :
    loss A Q = 0 ↔ ∀ j, ScalarOn Q (A j) := by
  sorry

end Liu2026
