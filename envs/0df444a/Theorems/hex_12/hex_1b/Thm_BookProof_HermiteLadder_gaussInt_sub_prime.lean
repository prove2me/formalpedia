-- Prove2me | Theorems.hex_12.hex_1b.Thm_BookProof_HermiteLadder_gaussInt_sub_prime
-- name    : BookProof.HermiteLadder.gaussInt_sub_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:45:49.702146+00:00
-- url     : https://prove2.me/theorems/121b3e12-a24c-4917-8e61-5a7a339e19b4
-- title:
--   BookProof.HermiteLadder.gaussInt_sub'
-- statement:
--   BookProof.HermiteLadder.gaussInt_sub'

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.gaussInt_sub'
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

theorem BookProof.HermiteLadder.gaussInt_sub_prime (r s : MvPolynomial (Fin d) ℂ) :
    gaussInt (r - s) = gaussInt r - gaussInt s := by sorry
