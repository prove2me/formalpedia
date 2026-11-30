-- Prove2me | Theorems.hex_03.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_actM_tw
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.actM_tw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:18:19.9286+00:00
-- url     : https://prove2.me/theorems/03ed0768-97d4-5fcc-a862-0ee96c031d46
-- title:
--   Twisted Dual Lemmas: act M tw
-- statement:
--   The Twisted Dual Lemmas construction uses the act M tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/DualLowestKTypeOfStandard.lean#L71-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/DualLowestKTypeOfStandard.lean#L71-L93

import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Definitions.hex_da.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DualLowestKTypeOfStandard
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.actM_tw {M : Type*} [AddCommGroup M] [Module ℂ M] {ε : Fin n → Bool}
    (E : Fin n → Fin n → Module.End ℂ M) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG (ε ∘ Fin.rev) X) :
    actM E (phiR X) = actM (twE ε E) X := by sorry
