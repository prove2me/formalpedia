-- Prove2me | Theorems.hex_45.hex_0a.Thm_PositivityTheory_UnitaryDecomposition_X4_num_Y
-- name    : PositivityTheory.UnitaryDecomposition.X4.num_Y
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:14.360678+00:00
-- url     : https://prove2.me/theorems/450a6bc6-6afb-51d2-b3fd-ccdcc629bc1e
-- title:
--   X4: num Y
-- statement:
--   The X4 construction uses the num Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L41-L49

import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem PositivityTheory.UnitaryDecomposition.X4.num_Y {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hx : 9 ≤ x) (hnx : (N : ℝ) ≤ x) :
    64 * (N : ℝ) * ((N : ℝ) + 2 * x ^ (8 * N)) ^ 2 ≤ x ^ (20 * N) := by sorry
