-- Prove2me | solution 1 for BookProof.HermiteBandHigher.IsBand2.isBandDeg_two
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:52:44.736561+00:00
-- url     : https://prove2.me/submissions/caf7ffb8-c2c8-486a-a057-765e52e184bb

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.IsBand2.isBandDeg_two
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_12.hex_29.Thm_BookProof_HermiteBandHigher_IsBandR_isBandDeg
import Theorems.hex_83.hex_8b.Thm_BookProof_HermiteBandHigher_IsBand2_isBandR_two
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteBand

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (h : IsBand2 T) : IsBandDeg 2 T := (IsBand2.isBandR_two h).isBandDeg
