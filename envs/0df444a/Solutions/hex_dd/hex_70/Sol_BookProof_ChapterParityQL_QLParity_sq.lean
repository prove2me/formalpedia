-- Prove2me | solution 1 for BookProof.ChapterParityQL.QLParity_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T00:12:07.03898+00:00
-- url     : https://prove2.me/submissions/a1a69b40-b613-48d7-8b09-b636e74cfaf6

-- Generated from ChapterParityQL.lean — solution of BookProof.ChapterParityQL.QLParity_sq
import Mathlib
import Definitions.hex_ec.hex_b2.Def_ChapterParityQL
import Theorems.hex_df.hex_15.Thm_BookProof_ChapterParity_mgamma0_sq
import Theorems.hex_f7.hex_74.Thm_BookProof_ChapterParity_pauli2_sq
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_5b.hex_5d.Def_ChapterParity
open BookProof.ChapterParityQL



open Matrix
open scoped Kronecker


open BookProof.ChapterA3
open BookProof.ChapterParity

set_option maxHeartbeats 1000000 in
theorem solution : QLParity * QLParity = -1 := by

  unfold QLParity
  rw [neg_mul_neg, ← Matrix.mul_kronecker_mul, pauli2_sq, mgamma0_sq,
    show (-1 : Matrix (Fin 4) (Fin 4) ℂ) = (-1 : ℂ) • 1 from by simp,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]
  simp
