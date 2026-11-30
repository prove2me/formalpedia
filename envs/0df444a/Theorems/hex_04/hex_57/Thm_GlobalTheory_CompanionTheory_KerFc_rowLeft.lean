-- Prove2me | Theorems.hex_04.hex_57.Thm_GlobalTheory_CompanionTheory_KerFc_rowLeft
-- name    : GlobalTheory.CompanionTheory.KerFc.rowLeft
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:01:47.033148+00:00
-- url     : https://prove2.me/theorems/04577c56-b274-5d6f-a36e-5038b18a9232
-- title:
--   Ker Fc: row Left
-- statement:
--   The Ker Fc construction uses the row Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L69-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L69-L120

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_cc.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.rowLeft (hLS : LtSob) (hLC : LtComm) : RowLeft := by sorry
