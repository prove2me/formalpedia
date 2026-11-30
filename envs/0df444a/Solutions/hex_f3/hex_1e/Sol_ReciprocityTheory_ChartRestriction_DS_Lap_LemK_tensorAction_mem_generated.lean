-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.tensorAction_mem_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:18:31.513846+00:00
-- url     : https://prove2.me/submissions/10c91ce4-f09b-4c47-b9c2-80fc45a88bd9

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_d6.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generatedSubmodule_stable
import Theorems.hex_30.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_entry_bounds_of_partialSum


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
theorem _root_.solution {f : Fin n → M} (hf : ∀ c, f c ∈ genSub E V) (a b : Fin n) :
    ∀ c, tensV E a b f c ∈ genSub E V := by
  intro c
  rw [entry_bounds_of_partialSum]
  refine Submodule.add_mem _ (generatedSubmodule_stable a b (hf c)) ?_
  split_ifs
  · exact hf b
  · exact Submodule.zero_mem _
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
