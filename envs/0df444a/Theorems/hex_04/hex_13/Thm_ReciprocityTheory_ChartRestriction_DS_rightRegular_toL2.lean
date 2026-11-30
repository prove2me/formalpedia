-- Prove2me | Theorems.hex_04.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_toL2
-- name    : ReciprocityTheory.ChartRestriction.DS.rightRegular_toL2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:19.012926+00:00
-- url     : https://prove2.me/theorems/0413bebc-3443-5c5c-a780-5fb931425315
-- title:
--   DS: right Regular to L2
-- statement:
--   The DS construction uses the right Regular to L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L82-L107

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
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
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.rightRegular_toL2 (ε : Fin n → Bool) (F : Matrix (Fin n) (Fin n) ℂ → ℂ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) : rreg ε g (toL2 ε F) = toL2 ε (fun x => F (x * g)) := by sorry
