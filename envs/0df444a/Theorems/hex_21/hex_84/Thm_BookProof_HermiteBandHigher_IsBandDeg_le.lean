-- Prove2me | Theorems.hex_21.hex_84.Thm_BookProof_HermiteBandHigher_IsBandDeg_le
-- name    : BookProof.HermiteBandHigher.IsBandDeg.le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:02:00.486188+00:00
-- url     : https://prove2.me/theorems/218404fe-88f5-438f-87bc-778033837a08
-- title:
--   `BookProof.HermiteBandHigher.IsBandDeg.le` {m m' : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hm : m ≤ m') (h : IsBandDeg m T) : IsBandDeg m' T
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBandDeg.le` {m m' : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hm : m ≤ m') (h : IsBandDeg m T) : IsBandDeg m' T
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBandDeg.le`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBandDeg.le
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.IsBandDeg.le {m m' : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hm : m ≤ m') (h : IsBandDeg m T) : IsBandDeg m' T := by sorry
