-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.xs_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:11:33.986012+00:00
-- url     : https://prove2.me/submissions/bcb97ab3-ad8b-4ee9-b268-19331eb72898

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
import Theorems.hex_d2.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_twT_apply
import Theorems.hex_9b.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_twT_ee
import Theorems.hex_6b.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_mem_Xs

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {S : Submodule ℂ M} {θ : ℝ}
    {f : Fin n → M} (h : f ∈ Xs (eeVd E) S θ) : twT ε f ∈ Xs (eeV (twE ε E)) S θ := by
  rw [mem_Xs] at h ⊢
  refine ⟨fun c => ?_, ?_⟩
  · rw [twT_apply]; exact S.smul_mem _ (h.1 _)
  · rw [twT_ee, h.2, map_smul]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
