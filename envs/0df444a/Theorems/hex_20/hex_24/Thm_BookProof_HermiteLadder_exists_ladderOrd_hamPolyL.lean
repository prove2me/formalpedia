-- Prove2me | Theorems.hex_20.hex_24.Thm_BookProof_HermiteLadder_exists_ladderOrd_hamPolyL
-- name    : BookProof.HermiteLadder.exists_ladderOrd_hamPolyL
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:45:52.835091+00:00
-- url     : https://prove2.me/theorems/2024d5c1-4ebe-450b-9d68-5e937d670c66
-- title:
--   `BookProof.HermiteLadder.exists_ladderOrd_hamPolyL` (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) : ∃ n, LadderOrd (hamPolyL S q) n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteLadderOrder`.
--
--   `BookProof.HermiteLadder.exists_ladderOrd_hamPolyL` (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) : ∃ n, LadderOrd (hamPolyL S q) n
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteLadder.exists_ladderOrd_hamPolyL`.

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.exists_ladderOrd_hamPolyL
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.HermiteLadder



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs BookProof.DegSchrodinger
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem BookProof.HermiteLadder.exists_ladderOrd_hamPolyL (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) :
    ∃ n, LadderOrd (hamPolyL S q) n := by sorry
