-- Prove2me | Theorems.hex_1d.hex_99.Thm_GlobalTheory_CompanionTheory_KerFc_evAdj
-- name    : GlobalTheory.CompanionTheory.KerFc.evAdj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:31.300856+00:00
-- url     : https://prove2.me/theorems/1d99337c-436a-589a-b404-735debe133bc
-- title:
--   Ker Fc: ev Adj
-- statement:
--   The Ker Fc construction uses the ev Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EigenvalueAdjointFacts.lean#L61-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EigenvalueAdjointFacts.lean#L61-L102

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_df.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFacts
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

theorem GlobalTheory.CompanionTheory.KerFc.evAdj : EvAdj := by sorry
