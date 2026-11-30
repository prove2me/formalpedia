-- Prove2me | Theorems.hex_26.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_fct_trace_star
-- name    : ReciprocityTheory.ChartRestriction.DS.fct_trace_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:35.85315+00:00
-- url     : https://prove2.me/theorems/2630ffe6-6402-500f-a33a-5a6703fbb9a0
-- title:
--   DS: fct trace star
-- statement:
--   The DS construction uses the fct trace star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L36-L41

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.fct_trace_star (T : S7.KType ε Λ) (k : S7.KG ε) :
    star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) =
      ∑ a, ⟪T.op k (stdOrthonormalBasis ℂ T.V a), stdOrthonormalBasis ℂ T.V a⟫_ℂ := by sorry
