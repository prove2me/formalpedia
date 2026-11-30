-- Prove2me | Theorems.hex_2e.hex_34.Thm_BookProof_HermiteLadder_pgLp_smul_prime
-- name    : BookProof.HermiteLadder.pgLp_smul_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:45:57.255286+00:00
-- url     : https://prove2.me/theorems/2e340a2d-75bc-4716-b256-0519f1b4c4b8
-- title:
--   BookProof.HermiteLadder.pgLp_smul'
-- statement:
--   BookProof.HermiteLadder.pgLp_smul'

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.pgLp_smul'
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
open BookProof.HermiteProductCore
open BookProof.HermiteLadder



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs BookProof.DegSchrodinger
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem BookProof.HermiteLadder.pgLp_smul_prime (c : ℂ) (p : MvPolynomial (Fin d) ℂ) : pgLp (c • p) = c • pgLp p := by sorry
