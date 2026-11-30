-- Prove2me | Theorems.hex_48.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_rdv_of_linear
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.rdv_of_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:29:04.803661+00:00
-- url     : https://prove2.me/theorems/4869145f-b9e1-59b1-8e30-da545c1bd771
-- title:
--   Exponential Slope Derivatives: rdv of linear
-- statement:
--   The Exponential Slope Derivatives construction uses the rdv of linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L32-L43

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.rdv_of_linear {n : ℕ} (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (g X Y : Matrix (Fin n) (Fin n) ℂ)
    (Lf : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hf : ∀ t : ℝ, f (g * NormedSpace.exp ((t : ℂ) • X)) = Lf (NormedSpace.exp ((t : ℂ) • Y))) :
    S7.RdV X f g = Lf Y := by sorry
