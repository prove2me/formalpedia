-- Prove2me | Theorems.hex_24.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_add_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lowestKType_add_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:53.106145+00:00
-- url     : https://prove2.me/theorems/2402ee27-97d5-5b68-b549-bfd8d8510565
-- title:
--   Lem K: lowest KType add single
-- statement:
--   The Lem K construction uses the lowest KType add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L202-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L202-L204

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lowestKType_add_single (ε : Fin n → Bool) (lam : Fin n → ℝ) (s : Fin n) :
    lowK ε (lam + Pi.single s 1) = lowK ε lam + Pi.single s 1 := by sorry
