-- Prove2me | Theorems.hex_00.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_fm_formB_add_left
-- name    : ReciprocityTheory.ChartRestriction.DS.fm_formB_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:03:47.435147+00:00
-- url     : https://prove2.me/theorems/0008b51e-2309-5396-8811-2efe7f3472e3
-- title:
--   DS: fm form B add left
-- statement:
--   The DS construction uses the fm form B add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L20-L21

import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_11.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FmFormBAddLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.fm_formB_add_left (f f' g : Fin n → D) : formB ε (f + f') g = formB ε f g + formB ε f' g := by sorry
