-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.qdet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:38.124159+00:00
-- url     : https://prove2.me/submissions/7649bd73-d1ca-4528-8f9a-2f2ab6fda756

import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution {B : Type*} [Ring B] [Algebra ℂ B] (S : Subalgebra ℂ B) (F : Fin n → Fin n → B)
    (hF : ∀ a b, F a b ∈ S) (u : ℂ) : Formalism.REAL.qdet F u ∈ S := by
  unfold Formalism.REAL.qdet Formalism.REAL.qminor
  refine S.sum_mem fun τ _ => S.mul_mem ?_ (list_prod_mem fun z hz => ?_)
  · rw [← zsmul_one]
    exact zsmul_mem S.one_mem _
  · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    unfold Formalism.REAL.Tm
    refine S.add_mem ?_ (hF _ _)
    split_ifs
    · exact S.algebraMap_mem _
    · exact S.zero_mem
end ReciprocityTheory.ChartRestriction.DS.ICD
