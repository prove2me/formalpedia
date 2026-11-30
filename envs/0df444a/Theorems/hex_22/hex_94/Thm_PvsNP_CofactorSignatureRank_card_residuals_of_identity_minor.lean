-- Prove2me | Theorems.hex_22.hex_94.Thm_PvsNP_CofactorSignatureRank_card_residuals_of_identity_minor
-- name    : PvsNP.CofactorSignatureRank.card_residuals_of_identity_minor
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T17:03:44.377477+00:00
-- url     : https://prove2.me/theorems/2294f933-794c-4b31-9a3f-4139fecbf2f2
-- title:
--   A visible identity minor forces many residual classes
-- statement:
--   Suppose each input vector over a finite ring determines a residual object with a readable affine-linear signature. If the signature matrix has an r-by-r identity submatrix, the number of distinct residual objects is at least the r-th power of the ring size. Residual objects may themselves be quotient classes.
-- source:
--   An identity minor in the high-degree signature of Boolean cofactors.

import Mathlib
set_option autoImplicit false

theorem PvsNP.CofactorSignatureRank.card_residuals_of_identity_minor {R Left Right Residual : Type} [Ring R] [Fintype R] [Fintype Left]
    (residual : (Left → R) → Residual) (read : Residual → Right → R)
    (constant : Right → R) (matrix : Left → Right → R)
    (signature : ∀ a j, read (residual a) j = constant j + ∑ i : Left, a i * matrix i j)
    (r : ℕ) (rows : Fin r ↪ Left) (columns : Fin r ↪ Right)
    (minor : ∀ i j : Fin r, matrix (rows i) (columns j) = if i = j then 1 else 0) :
    (Fintype.card R)^r ≤ Nat.card (Set.range residual) := by sorry
