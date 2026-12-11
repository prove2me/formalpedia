-- Prove2me | Theorems.hex_3d.hex_38.Thm_GlobalTheory_CompanionTheory_DivMult_div_multiplier
-- name    : GlobalTheory.CompanionTheory.DivMult.div_multiplier
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:18:06.017604+00:00
-- url     : https://prove2.me/theorems/3d38f06a-ddb6-56fa-8cc4-17eb62adc16e
-- title:
--   Div Mult: div multiplier
-- statement:
--   The Div Mult construction uses the div multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L88-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L88-L120

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_bc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric GlobalTheory.Cont
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivMult
variable {h F A : ℂ → ℂ} {R : ℝ}

theorem GlobalTheory.CompanionTheory.DivMult.div_multiplier : ResidueKilled.Tr.Div := by sorry
