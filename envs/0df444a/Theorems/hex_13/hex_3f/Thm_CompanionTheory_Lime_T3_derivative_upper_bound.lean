-- Prove2me | Theorems.hex_13.hex_3f.Thm_CompanionTheory_Lime_T3_derivative_upper_bound
-- name    : CompanionTheory.Lime.T3.derivative_upper_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:55:34.485753+00:00
-- url     : https://prove2.me/theorems/133f6c90-b5d3-5c70-84d7-f8981290ec81
-- title:
--   T3: derivative upper bound
-- statement:
--   The T3 construction uses the derivative upper bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/DerivativeUpperBound.lean#L53-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/DerivativeUpperBound.lean#L53-L116

import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Definitions.hex_2b.hex_20.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM)

theorem CompanionTheory.Lime.T3.derivative_upper_bound : DUp := by sorry
