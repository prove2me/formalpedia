-- Prove2me | Theorems.hex_33.hex_27.Thm_ssc_canonical_rank
-- name    : ssc_canonical_rank
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:19.577448+00:00
-- url     : https://prove2.me/theorems/3327d4a1-9ff6-59e8-8edd-919fbc2ae331
-- title:
--   The number of first compatible rows is at most the binary matrix rank
-- statement:
--   Order the rows of a binary matrix by increasing weight. If every selected row is the first nonzero entry in some column, the number of selected rows is at most the rank over $\mathbb F_2$. This is the canonical-representative argument in the linkage count.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 5.3, canonical linkage count, p. 11

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

theorem ssc_canonical_rank {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) (K : Finset (Fin r))
    (first : ∀ i ∈ K, ∃ j, M i j = 1 ∧ ∀ h < i, M h j = 0) : K.card ≤ M.rank := by sorry
