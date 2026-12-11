-- Prove2me | Theorems.hex_08.hex_75.Thm_Cao2026_trace_pow_of_charpoly
-- name    : Cao2026.trace_pow_of_charpoly
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:45:36.022191+00:00
-- url     : https://prove2.me/theorems/08759e35-4f41-5306-8a8a-da1f76b68c54
-- title:
--   Power sums of the spectrum of a real symmetric matrix
-- statement:
--   If $S$ is a real symmetric matrix with $\operatorname{charpoly}S=\prod_i(X-\lambda_i)$ then $\operatorname{tr}S^k=\sum_i\lambda_i^k$ for every $k\ge0$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 2.1, definition of $s_k$

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem trace_pow_of_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hsym : S.IsSymm) {Λ : n → ℝ}
    (h : S.charpoly = ∏ i, (X - C (Λ i))) (k : ℕ) : (S ^ k).trace = ∑ i, Λ i ^ k := by sorry

end Cao2026
