-- Prove2me | solution 1 for BookProof.ChapterMajoranaProp74.majoranaFourier_prop74_Rj
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:47:03.287265+00:00
-- url     : https://prove2.me/submissions/55a6a70c-a79f-405f-b08d-bd112d351e6e

-- Generated from ChapterMajoranaProp74.lean — solution of BookProof.ChapterMajoranaProp74.majoranaFourier_prop74_Rj
import Mathlib
import Definitions.hex_39.hex_64.Def_ChapterMajoranaProp74
import Theorems.hex_aa.hex_18.Thm_BookProof_ChapterMajoranaProp74_prop74_Rj_comm
import Theorems.hex_b4.hex_e1.Thm_BookProof_ChapterMajoranaFourier_gamma0_nslash_anticomm
import Theorems.hex_fa.hex_15.Thm_BookProof_ChapterMajoranaFourier_gamma0_sq
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_a6.hex_77.Def_ChapterMajoranaFourier
open BookProof.ChapterMajoranaProp74



open Matrix


open BookProof.ChapterMajoranaFourier
open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution (n : Fin 3 → ℝ) (c s pj : ℝ) :
    Dmat (dgamma 0) pj * Sinv (Aop n) c s = Sinv (Aop n) c s * Dmat (dgamma 0) pj := by

  exact prop74_Rj_comm (dgamma 0) (nslash n) gamma0_sq (gamma0_nslash_anticomm n) c s pj
