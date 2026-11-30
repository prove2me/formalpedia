-- Prove2me | Theorems.hex_35.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_jsj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.jsj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:35:07.680587+00:00
-- url     : https://prove2.me/theorems/351a097b-191a-5b90-a874-5701cdc8e7d1
-- title:
--   Curve Continuity: jsj
-- statement:
--   The Curve Continuity construction uses the jsj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L140-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L140-L151

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.jsj {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) :
    Formalism.REAL.Jm ε * (Matrix.single a b (1 : ℂ))ᴴ * Formalism.REAL.Jm ε = ((sg ε a b : ℝ) : ℂ) • Matrix.single b a 1 := by sorry
