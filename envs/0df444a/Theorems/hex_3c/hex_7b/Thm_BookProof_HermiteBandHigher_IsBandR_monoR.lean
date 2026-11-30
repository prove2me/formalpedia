-- Prove2me | Theorems.hex_3c.hex_7b.Thm_BookProof_HermiteBandHigher_IsBandR_monoR
-- name    : BookProof.HermiteBandHigher.IsBandR.monoR
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:04:03.094989+00:00
-- url     : https://prove2.me/theorems/3c7b574a-a5cf-42c3-bd48-ef93cd47c023
-- title:
--   `BookProof.HermiteBandHigher.IsBandR.monoR` {r r' m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hr : r ≤ r') (h : IsBandR r m T) : IsBandR r' m T
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBandR.monoR` {r r' m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hr : r ≤ r') (h : IsBandR r m T) : IsBandR r' m T
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBandR.monoR`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBandR.monoR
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

theorem BookProof.HermiteBandHigher.IsBandR.monoR {r r' m : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hr : r ≤ r') (h : IsBandR r m T) : IsBandR r' m T := by sorry
