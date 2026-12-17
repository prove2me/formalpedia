-- Prove2me | Theorems.hex_34.hex_04.Thm_Sublemma_MO_mo_182626
-- name    : Sublemma.MO.mo_182626
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:31.347271+00:00
-- url     : https://prove2.me/theorems/3404d8cd-7920-5a43-b80d-4bd744df8df3
-- title:
--   Hankel matrix commuting with a Jacobi matrix
-- statement:
--   # Hankel matrix commuting with a Jacobi matrix
--
--   Source: https://mathoverflow.net/questions/182626
--   Credit: @JeremyDevs
--
--   Question (MathOverflow 182626, 2014). For the semi-infinite Hilbert matrix
--   `H_{i,j} = 1/(i+j-1)` (`i, j ≥ 1`) the semi-infinite Jacobi (symmetric tridiagonal) matrix with
--   `T_{n,n} = 2n(n-1)`, `T_{n,n+1} = T_{n+1,n} = -n^2` commutes (formally) with `H`. The question
--   asks for a systematic way to find such `T` for a given Hankel matrix, and second: is any other
--   example of a commuting Hankel and Jacobi matrix known?
--
--   `main` formalizes the second part with the example given on the page: for every complex `q`
--   (avoiding the poles), the Hankel matrix `H_{i,j} = 1/(q+i+j-1)` commutes with the Jacobi matrix
--   `T_{n,n} = 2n(q+n-1)`, `T_{n,n+1} = T_{n+1,n} = -n(q+n)` (the case `q = 0` is the Hilbert
--   example).
--
--   Conventions:
--   * Indices are natural numbers `≥ 1`; `H q i j` and `T q i j` are the entries; `T` vanishes off
--     the three central diagonals.
--   * "Formally commuting" means that for all `i, j ≥ 1` the entries of `HT` and `TH`, which are
--     finite sums because `T` is tridiagonal, agree. The sums are taken over `k ∈ [1, i+j+1]`, a range
--     containing every `k ≥ 1` with a possibly nonzero term (`|k - j| ≤ 1`, resp. `|k - i| ≤ 1`).
--   * The hypothesis `q + n ≠ 0` for all `n ≥ 1` excludes the poles of `H`.
--   * The first part of the question (a systematic method) is not formalized.
-- source:
--   https://mathoverflow.net/questions/182626

import Mathlib
import Definitions.hex_b0.hex_7c.Def_Sublemma_Rem_mo_182626

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_182626 : ∀ q : ℂ, (∀ n : ℕ, 1 ≤ n → q + n ≠ 0) →
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ∑ k ∈ Finset.Icc 1 (i + j + 1), H q i k * T q k j =
        ∑ k ∈ Finset.Icc 1 (i + j + 1), T q i k * H q k j := by sorry
end Sublemma.MO
