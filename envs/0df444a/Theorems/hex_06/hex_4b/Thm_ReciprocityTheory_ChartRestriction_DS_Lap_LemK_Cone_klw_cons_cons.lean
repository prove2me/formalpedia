-- Prove2me | Theorems.hex_06.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_klw_cons_cons
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.klw_cons_cons
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:09:19.865435+00:00
-- url     : https://prove2.me/theorems/064b327d-a5f0-57e9-b46f-07e8753e0a6b
-- title:
--   Cone: klw cons cons
-- statement:
--   The Cone construction uses the klw cons cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L20-L36

import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.klw_cons_cons (a b : Fin n) (p q : Fin n × Fin n) (w w' : List (Fin n × Fin n)) :
    adLW a b (p :: w) (q :: w') =
      (if w' = w then adL a b p q else 0) + (if q = p then adLW a b w w' else 0) := by sorry
