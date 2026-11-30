-- Prove2me | Theorems.hex_2c.hex_2c.Thm_BookProof_HermiteBandHigher_IsBandR_smul
-- name    : BookProof.HermiteBandHigher.IsBandR.smul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:04:04.388103+00:00
-- url     : https://prove2.me/theorems/2c2c6cbb-d59b-477d-b92d-fe726e8fb145
-- title:
--   `BookProof.HermiteBandHigher.IsBandR.smul` {r m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (c : ℂ) (hT : IsBandR r m T) : IsBandR r m (c • T)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBandR.smul` {r m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (c : ℂ) (hT : IsBandR r m T) : IsBandR r m (c • T)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBandR.smul`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBandR.smul
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBand
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.IsBandR.smul {r m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (c : ℂ) (hT : IsBandR r m T) : IsBandR r m (c • T) := by sorry
