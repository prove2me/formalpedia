-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_wt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:19:19.049411+00:00
-- url     : https://prove2.me/submissions/da872420-270c-4e1e-87d8-840a40c0d5ef

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_01.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_phSum
import Theorems.hex_ec.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_fockWeight_wedge_lowerModes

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    fockWt ε s = rhoHol ε - rhoN ε + phSum (gcPh ε s) := by
  rw [gc_phSum ε hs, ← fockWeight_wedge_lowerModes]
  unfold fockWt
  have e1 := Finset.sum_sdiff (f := fun k => modeWt ε (finProdFinEquiv.symm k))
    (Finset.inter_subset_left : s ∩ (lowerWedgeAlt ε).1 ⊆ s)
  have e2 := Finset.sum_sdiff (f := fun k => modeWt ε (finProdFinEquiv.symm k))
    (Finset.inter_subset_right : s ∩ (lowerWedgeAlt ε).1 ⊆ (lowerWedgeAlt ε).1)
  have d1 : s \ (s ∩ (lowerWedgeAlt ε).1) = s \ (lowerWedgeAlt ε).1 := by
    ext; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have d2 : (lowerWedgeAlt ε).1 \ (s ∩ (lowerWedgeAlt ε).1) = (lowerWedgeAlt ε).1 \ s := by
    ext; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [d1] at e1
  rw [d2] at e2
  rw [← e1, ← e2]
  abel
end ReciprocityTheory.ChartRestriction.DS.TRGap
