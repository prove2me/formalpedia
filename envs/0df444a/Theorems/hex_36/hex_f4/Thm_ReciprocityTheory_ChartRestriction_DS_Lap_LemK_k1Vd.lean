-- Prove2me | Theorems.hex_36.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k1Vd
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k1Vd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:31:42.191395+00:00
-- url     : https://prove2.me/theorems/36f49f0a-514c-5969-954a-0901f8b6b4fb
-- title:
--   Lem K: k1 Vd
-- statement:
--   The Lem K construction uses the k1 Vd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/DualKTypeOfStandardKType.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/DualKTypeOfStandardKType.lean#L37-L38

import Definitions.hex_53.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_WeightVectorTensorEqDual
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Definitions.hex_f2.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DualKTypeOfStandardKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS DualRepresentationReversal

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k1Vd (n : ℕ) : LowestKTypeEulerTensorDual n := by sorry
