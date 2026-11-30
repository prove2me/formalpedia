-- Prove2me | Theorems.hex_01.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_H_mid
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.H_mid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:20.344173+00:00
-- url     : https://prove2.me/theorems/0154fff2-2a0f-54dc-8fac-6da7e3b9b5a4
-- title:
--   Standard Basis Embedding: H mid
-- statement:
--   The Standard Basis Embedding construction uses the H mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L171-L175

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.H_mid {c : Fin (2 * r + k + 1)} (hc : c.val = r + k) (b : Fin (2 * r + k + 1)) :
    Hpk k r c b = if c = b then -1 else 0 := by sorry
