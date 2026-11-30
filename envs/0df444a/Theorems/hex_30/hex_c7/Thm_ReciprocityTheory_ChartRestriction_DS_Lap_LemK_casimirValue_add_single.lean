-- Prove2me | Theorems.hex_30.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_casimirValue_add_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.casimirValue_add_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:40:30.68242+00:00
-- url     : https://prove2.me/theorems/30c7de1f-64d7-560d-8e3a-444b7e1fde24
-- title:
--   Lem K: casimir Value add single
-- statement:
--   The Lem K construction uses the casimir Value add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L195-L200

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.casimirValue_add_single (lam : Fin n → ℝ) (s : Fin n) :
    casVal (lam + Pi.single s 1) = casVal lam + n + 2 * thV lam s := by sorry
