-- Prove2me | Theorems.hex_42.hex_28.Thm_LefebvreLemmas_alg_int_matrix_odd_det
-- name    : LefebvreLemmas.alg_int_matrix_odd_det
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:27.712091+00:00
-- url     : https://prove2.me/theorems/42286e4b-20a3-5e34-a456-ca7ae5b0d4df
-- title:
--   Int matrix odd det
-- statement:
--   Let $A$ be an integer square matrix with $A \equiv I \pmod 2$ entrywise. Then $\det A$ is odd.
--   (Reducing modulo $2$, $\det A \equiv \det I = 1$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard parity argument for determinants, used e.g. in linear-algebra proofs in combinatorics such as the Oddtown theorem).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_int_matrix_odd_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (h : ∀ i j, Even (A i j - (1 : Matrix n n ℤ) i j)) : Odd A.det := by sorry
end LefebvreLemmas
