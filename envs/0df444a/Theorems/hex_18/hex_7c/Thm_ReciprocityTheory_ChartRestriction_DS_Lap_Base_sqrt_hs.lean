-- Prove2me | Theorems.hex_18.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_sqrt_hs
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.sqrt_hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:31:44.383676+00:00
-- url     : https://prove2.me/theorems/187c22e3-68b8-5285-b540-7b8a3089fbc8
-- title:
--   Base: sqrt hs
-- statement:
--   The Base construction uses the sqrt hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnipotentExpHaarSqrtBound.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnipotentExpHaarSqrtBound.lean#L71-L79

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S MeasureTheory
open scoped Matrix.Norms.Operator

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.sqrt_hs {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    Real.sqrt (S7.hs X) = ‖(unrealL m).symm X‖ := by sorry
