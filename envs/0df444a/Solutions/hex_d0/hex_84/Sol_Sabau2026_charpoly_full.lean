-- Prove2me | solution 1 for Sabau2026.charpoly_full
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:31.944909+00:00
-- url     : https://prove2.me/submissions/af189352-fe65-4331-a41b-0e0c26edadd9

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution : (-1 + W0).charpoly =
    Polynomial.X ^ 3 + Polynomial.C (34 / 5 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (7489 / 400) * Polynomial.X + Polynomial.C (456371 / 4000) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, W0, Matrix.one_apply]
  apply Polynomial.funext
  intro r
  simp
  ring


