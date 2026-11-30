-- Prove2me | Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_hasDerivAt_exp
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.hasDerivAt_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:33:32.389257+00:00
-- url     : https://prove2.me/theorems/1f632f8d-a61e-459a-8c58-69d06f3a937b
-- title:
--   Exponential Slope Derivatives: has Deriv At exp
-- statement:
--   The Exponential Slope Derivatives construction uses the has Deriv At exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L17-L21

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.hasDerivAt_exp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by sorry
