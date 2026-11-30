-- Prove2me | Theorems.hex_1b.hex_66.Thm_BookProof_HermiteBandHigher_isBandR1_annPoly
-- name    : BookProof.HermiteBandHigher.isBandR1_annPoly
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:04:39.909219+00:00
-- url     : https://prove2.me/theorems/1b661afc-22ba-4edc-afff-4fa2ee6c74fe
-- title:
--   `BookProof.HermiteBandHigher.isBandR1_annPoly` (i : Fin d) : IsBandR 1 1 (annPoly i)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.isBandR1_annPoly` (i : Fin d) : IsBandR 1 1 (annPoly i)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.isBandR1_annPoly`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.isBandR1_annPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.isBandR1_annPoly (i : Fin d) : IsBandR 1 1 (annPoly i) := by sorry
