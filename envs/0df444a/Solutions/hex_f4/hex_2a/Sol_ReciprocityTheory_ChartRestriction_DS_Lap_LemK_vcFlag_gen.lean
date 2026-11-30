-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcFlag_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:10:56.974056+00:00
-- url     : https://prove2.me/submissions/16a4a84f-5703-4f31-9075-fc1a4d887b61

import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Definitions.hex_bb.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeB
import Theorems.hex_54.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_le_genSub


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
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
variable (T : Fin n → Fin n → Module.End ℂ U) (g : Fin n → U) (r : Fin n → ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {t : Fin n} {k : ℕ} (h : k ≤ r t) : g t ∈ vcFlag T g r k :=
  vc_le_genSub T _ (Submodule.subset_span ⟨t, h, rfl⟩)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
