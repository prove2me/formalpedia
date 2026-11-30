-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.eulerAction_mem_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:10.588385+00:00
-- url     : https://prove2.me/submissions/a0a00cc9-2039-4fd9-8bb9-bb565a736300

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_d6.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generatedSubmodule_stable
import Theorems.hex_29.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eulerAction_apply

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
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {f : Fin n → M} (hf : ∀ c, f c ∈ genSub E V) : ∀ d, eeV E f d ∈ genSub E V := by
  intro d
  rw [eulerAction_apply]
  exact Submodule.sum_mem _ fun c _ => generatedSubmodule_stable c d (hf c)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
