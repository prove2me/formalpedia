-- Prove2me | Theorems.hex_1d.hex_db.Thm_GlobalTheory_CompanionTheory_KerFc_rowMatrix_holds
-- name    : GlobalTheory.CompanionTheory.KerFc.rowMatrix_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:41.196255+00:00
-- url     : https://prove2.me/theorems/1ddb3eb3-8e7b-4439-8a3b-4aa02b6716f4
-- title:
--   Ker Fc: row Matrix holds
-- statement:
--   The Ker Fc construction uses the row Matrix holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowMatrix.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowMatrix.lean#L55-L74

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_29.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.rowMatrix_holds : RowMatrix := by sorry
