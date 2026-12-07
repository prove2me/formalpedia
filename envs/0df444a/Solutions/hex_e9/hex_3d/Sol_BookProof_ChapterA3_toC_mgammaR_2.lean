-- Prove2me | solution 2 for BookProof.ChapterA3.toC_mgammaR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:18.288617+00:00
-- url     : https://prove2.me/submissions/57ade7c0-9b8a-4c6d-82f9-301b33e81145

-- Generated from ChapterA3c.lean — theorem BookProof.ChapterA3.toC_mgammaR
import Mathlib
import Definitions.hex_83.hex_c9.Def_ChapterA3c
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
open BookProof.ChapterA3


open Matrix
open scoped ComplexConjugate
theorem solution (μ : Fin 4) : toC (mgammaR μ) = mgamma μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
