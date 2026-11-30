-- Prove2me | Theorems.hex_00.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_eeF_le
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NT_eeF_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:03:15.213408+00:00
-- url     : https://prove2.me/theorems/00fde075-73cb-51e0-a293-382f756b2600
-- title:
--   Dec Inf: NT ee F le
-- statement:
--   The Dec Inf construction uses the NT ee F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L115-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L115-L132

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NT_eeF_le (dual : Bool) (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) (f : Fin n → D) :
    NT E j (eeF dual E f) ≤ (n : ℝ) ^ 2 * NT E (j + 1) f := by sorry
