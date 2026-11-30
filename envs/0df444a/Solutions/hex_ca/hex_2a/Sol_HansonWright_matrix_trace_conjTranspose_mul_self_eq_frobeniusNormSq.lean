-- Prove2me | solution 1 for HansonWright.matrix_trace_conjTranspose_mul_self_eq_frobeniusNormSq
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:05:07.427895+00:00
-- url     : https://prove2.me/submissions/a9f8ae7c-a46b-441a-87ce-f2441a0a466e

import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Tactic.NormNum

open HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.conjTranspose * A).trace = frobeniusNormSq A := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, HansonWright.frobeniusNormSq, pow_two]
  exact Finset.sum_comm

