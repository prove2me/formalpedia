-- Prove2me | Theorems.hex_17.hex_ab.Thm_Gram_MatrixProof_zero_matrix
-- name    : Gram.MatrixProof.zero_matrix
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:50:22.456788+00:00
-- url     : https://prove2.me/theorems/17ab431b-ebb9-5d34-b27b-de5d17e5687d
-- title:
--   Zero second moment
-- statement:
--   For every integer $k\ge2$, every finite law of nonnegative masses summing to one whose second-moment matrix vanishes has
--   $$
--   E_k(X)=0.
--   $$
--   This covers the degenerate input excluded by the positive minimum statement.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Section 1, p. 1

import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
open Gram.MatrixProof
open Finset
variable {I : Type} [Fintype I]
variable [DecidableEq I]
variable {A U : Mat I} {l : I → ℝ} {S : Type} [Fintype S]

omit [DecidableEq I] in
theorem Gram.MatrixProof.zero_matrix (k : ℕ) (hk : 2 ≤ k) (p : S → ℝ) (X : S → I → ℝ)
    (h : WithMatrix 0 p X) : energy (2*k) p X = 0 := by sorry
