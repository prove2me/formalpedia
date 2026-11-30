-- Prove2me | Theorems.hex_3d.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_trOp_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:31:42.891311+00:00
-- url     : https://prove2.me/theorems/3db16b24-79e2-5312-928c-de1bbd765a0c
-- title:
--   KType Isomorphism: tr Op apply
-- statement:
--   The KType Isomorphism construction uses the tr Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L29-L31

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_apply (F : Fin n → Fin n → Module.End ℂ V) (a b : Fin n)
    (x : EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) :
    trOp F a b x = eV V (F a b ((eV V).symm x)) := by sorry
