-- Prove2me | solution 1 for BookProof.HermiteBandHigher.isBandR1_momPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:54:13.606993+00:00
-- url     : https://prove2.me/submissions/d4ef34c9-81e8-4730-ac77-c2bfb4dafa0b

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.isBandR1_momPoly
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_86.hex_d3.Thm_BookProof_HermiteBandHigher_isBand1_isBandR_one
import Theorems.hex_35.hex_6b.Thm_BookProof_HermiteBand_isBand1_momPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (i : Fin d) : IsBandR 1 1 (momPoly i) := isBand1_isBandR_one (isBand1_momPoly i)
