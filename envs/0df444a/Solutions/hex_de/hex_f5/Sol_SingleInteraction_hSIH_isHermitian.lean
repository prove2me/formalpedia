-- Prove2me | solution 1 for SingleInteraction.hSIH_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T15:37:50.171791+00:00
-- url     : https://prove2.me/submissions/9ef02467-ea49-47c0-af56-2b5e32c84d2f

import Mathlib
import Definitions.hex_16.hex_5a.Def_SingleInteraction_hSIH

open SingleInteraction in
theorem solution : hSIH.IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, hSIH, twoQubit, Matrix.add_apply, Matrix.sub_apply]
  generalize s 0 = a
  generalize s 1 = b
  generalize t 0 = c
  generalize t 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [MIPRE.LCS.Pauli.X, MIPRE.LCS.Pauli.Y, MIPRE.LCS.Pauli.Z] <;> ring
