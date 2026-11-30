-- Prove2me | Theorems.hex_41.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_poly_le
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NT_poly_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:03:11.537216+00:00
-- url     : https://prove2.me/theorems/41add997-ec7e-5800-b1bc-3f6dca6683c9
-- title:
--   Dec Inf: NT poly le
-- statement:
--   The Dec Inf construction uses the NT poly le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L134-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L134-L159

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

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NT_poly_le (dual : Bool) (E : Fin n → Fin n → Module.End ℂ D) (p : Polynomial ℂ) (j : ℕ) :
    ∃ C : ℝ, ∀ f : Fin n → D, NT E j (Polynomial.aeval (eeF dual E) p f) ≤ C * NT E (j + p.natDegree) f := by sorry
