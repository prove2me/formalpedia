-- Prove2me | solution 2 for BookProof.HermiteBand.degree_add_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:32.412398+00:00
-- url     : https://prove2.me/submissions/4973a08d-0c14-4128-85d6-b60b6c06298b

-- Generated from ChapterHermiteBandCalculus.lean — theorem BookProof.HermiteBand.degree_add_single
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBand







noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis

variable {d : ℕ}
theorem solution (α : Fin d →₀ ℕ) (i : Fin d) :
    (α + Finsupp.single i 1).degree = α.degree + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
