-- Prove2me | Theorems.hex_01.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_fct_int_dk
-- name    : ReciprocityTheory.ChartRestriction.DS.fct_int_dk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:55:32.391225+00:00
-- url     : https://prove2.me/theorems/011e9113-9bfb-53a1-94d4-8587233bbb3e
-- title:
--   DS: fct int dk
-- statement:
--   The DS construction uses the fct int dk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L43-L45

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

theorem ReciprocityTheory.ChartRestriction.DS.fct_int_dk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : S7.KG ε → E) :
    ∫ k, f k ∂(dk ε) = ((S7.muK ε Set.univ).toReal)⁻¹ • ∫ k, f k ∂(S7.muK ε) := by sorry
