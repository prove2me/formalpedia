-- Prove2me | Theorems.hex_23.hex_27.Thm_NullConeExactAxialAudit_no_nonempty_finite_weyl_pair
-- name    : NullConeExactAxialAudit.no_nonempty_finite_weyl_pair
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T20:10:34.496731+00:00
-- url     : https://prove2.me/theorems/2327132d-4da4-549a-a211-22e8b0c61a55
-- title:
--   A non-root-of-unity Weyl phase excludes an invertible matrix pair
-- statement:
--   Two invertible complex square matrices of positive size cannot obey U V = phase times V U if no positive power of phase equals one. This is the determinant obstruction used in the exact axial audit in Trial 104.
-- source:
--   https://arxiv.org/html/2611.34924v1#S4.E12a

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem NullConeExactAxialAudit.no_nonempty_finite_weyl_pair {n : ℕ} {phase : ℂ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (not_root : ∀ m : ℕ, 0 < m → phase ^ m ≠ 1)
    (invertibleU : U.det ≠ 0) (invertibleV : V.det ≠ 0)
    (relation : U * V = phase • (V * U)) : False := by
  sorry
