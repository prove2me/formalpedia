-- Prove2me | Theorems.hex_09.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_isClosed_setUH
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.isClosed_setUH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:42:06.657277+00:00
-- url     : https://prove2.me/theorems/09185636-46ea-5cb3-9605-5044307d6341
-- title:
--   Fwd: is Closed set UH
-- statement:
--   The Fwd construction uses the is Closed set UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L34-L38

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.isClosed_setUH (k r : ℕ) : IsClosed {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)} := by sorry
