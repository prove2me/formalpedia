-- Prove2me | Theorems.hex_45.hex_35.Thm_BookProof_HermiteBandHigher_gpow_mono
-- name    : BookProof.HermiteBandHigher.gpow_mono
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:00:46.295329+00:00
-- url     : https://prove2.me/theorems/4535c5e1-498f-472d-a1bb-97543a74a15d
-- title:
--   `BookProof.HermiteBandHigher.gpow_mono` {m m' : ℕ} (h : m ≤ m') (n : ℕ) : gpow m n ≤ gpow m' n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.gpow_mono` {m m' : ℕ} (h : m ≤ m') (n : ℕ) : gpow m n ≤ gpow m' n
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.gpow_mono`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.gpow_mono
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

theorem BookProof.HermiteBandHigher.gpow_mono {m m' : ℕ} (h : m ≤ m') (n : ℕ) : gpow m n ≤ gpow m' n := by sorry
