-- Prove2me | solution 3 for BookProof.ChapterA3.toC_mgammaR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:45.68859+00:00
-- url     : https://prove2.me/submissions/94e34833-04aa-49d1-b131-2feb34e43761

-- Generated from ChapterA3c.lean — theorem BookProof.ChapterA3.toC_mgammaR
import Mathlib
import Definitions.hex_83.hex_c9.Def_ChapterA3c
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
open BookProof.ChapterA3


open Matrix
open scoped ComplexConjugate
theorem solution (μ : Fin 4) : toC (mgammaR μ) = mgamma μ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toC; try unfold mgammaR; try unfold mgamma; first | rfl | omega | ring | norm_num | simp_all | grind)
