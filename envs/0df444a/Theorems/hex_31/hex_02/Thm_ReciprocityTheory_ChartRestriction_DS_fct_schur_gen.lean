-- Prove2me | Theorems.hex_31.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_fct_schur_gen
-- name    : ReciprocityTheory.ChartRestriction.DS.fct_schur_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:55:36.476273+00:00
-- url     : https://prove2.me/theorems/3102b515-7da4-5482-91ea-eb1d6550284b
-- title:
--   DS: fct schur gen
-- statement:
--   The DS construction uses the fct schur gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L47-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L47-L87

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

theorem ReciprocityTheory.ChartRestriction.DS.fct_schur_gen (T : S7.KType ε Λ) (P : T.V →L[ℂ] T.V) :
    ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) •
        ∫ k, T.op k * P * T.op k⁻¹ ∂(S7.muK ε) =
      LinearMap.trace ℂ T.V (P : T.V →ₗ[ℂ] T.V) • (1 : T.V →L[ℂ] T.V) := by sorry
