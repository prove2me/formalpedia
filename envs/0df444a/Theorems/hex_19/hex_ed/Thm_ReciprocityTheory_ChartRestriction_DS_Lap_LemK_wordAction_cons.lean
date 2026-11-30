-- Prove2me | Theorems.hex_19.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_wordAction_cons
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.wordAction_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:25:31.809492+00:00
-- url     : https://prove2.me/theorems/19ed7db6-9a50-5a64-8929-000e08094301
-- title:
--   Lem K: word Action cons
-- statement:
--   The Lem K construction uses the word Action cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L69-L71

import Definitions.hex_f3.hex_0a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_MemEigenTensorSpaceIff
import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.wordAction_cons (E : Fin n → Fin n → Module.End ℂ M) (p : Fin n × Fin n) (w : List (Fin n × Fin n))
    (x : M) : wordE E (p :: w) x = E p.1 p.2 (wordE E w x) := by sorry
