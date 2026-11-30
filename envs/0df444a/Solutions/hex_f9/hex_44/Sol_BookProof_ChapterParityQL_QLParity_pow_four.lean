-- Prove2me | solution 1 for BookProof.ChapterParityQL.QLParity_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:13:08.182258+00:00
-- url     : https://prove2.me/submissions/bf65277e-2748-4bc3-baf1-6881ebf9b479

-- Generated from ChapterParityQL.lean — solution of BookProof.ChapterParityQL.QLParity_pow_four
import Mathlib
import Definitions.hex_ec.hex_b2.Def_ChapterParityQL
import Theorems.hex_dd.hex_70.Thm_BookProof_ChapterParityQL_QLParity_sq
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_5b.hex_5d.Def_ChapterParity
open BookProof.ChapterParityQL



open Matrix
open scoped Kronecker


open BookProof.ChapterA3
open BookProof.ChapterParity

set_option maxHeartbeats 1000000 in
theorem solution : QLParity * QLParity * (QLParity * QLParity) = 1 := by

  rw [QLParity_sq]; simp
