-- Prove2me | Theorems.hex_06.hex_21.Thm_PositivityTheory_UnitaryDecomposition_X4_num_D
-- name    : PositivityTheory.UnitaryDecomposition.X4.num_D
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:36:39.749707+00:00
-- url     : https://prove2.me/theorems/06213289-6b5d-572b-afbc-f44c961316ad
-- title:
--   X4: num D
-- statement:
--   The X4 construction uses the num D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L29-L39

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

theorem PositivityTheory.UnitaryDecomposition.X4.num_D {n : ℕ} {x : ℝ} (hx : 16 ≤ x) (hnx : (n : ℝ) ≤ x) :
    (x ^ (30 * (n + 1) ^ 2)) ^ 2 * (2 * (16 * (n : ℝ) ^ 2) ^ (2 * n ^ 2)) ≤ x ^ (67 * (n + 1) ^ 2) := by sorry
