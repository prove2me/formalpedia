-- Prove2me | Theorems.hex_2d.hex_c2.Thm_GlobalTheory_T_charpolyRev_neg_finSumBlockDiagonalMatrix
-- name    : GlobalTheory.T.charpolyRev_neg_finSumBlockDiagonalMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:15.886485+00:00
-- url     : https://prove2.me/theorems/2dc2cffb-a4af-54e0-8606-b52ebfcd8c64
-- title:
--   T: charpoly Rev neg fin Sum Block Diagonal Matrix
-- statement:
--   The T construction uses the charpoly Rev neg fin Sum Block Diagonal Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyRevNegFinSumBlockDiagonalMatrixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyRevNegFinSumBlockDiagonalMatrixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrix
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charpolyRev_neg_finSumBlockDiagonalMatrix : ∀ {R : Type} [CommRing R] {M N : ℕ} (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R), Matrix.charpolyRev (-(blockSum a b)) = Matrix.charpolyRev (-a) * Matrix.charpolyRev (-b) := by sorry
