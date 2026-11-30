-- Prove2me | solution 1 for PositivityTheory.jumpWindows.CornerBlockIndex.nhds_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:09:59.559889+00:00
-- url     : https://prove2.me/submissions/d962319e-d2dd-4e60-959d-4b5604d0abe7

import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_IntegralMem
import Theorems.hex_a5.hex_9e.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_isOpen_O
import Theorems.hex_fb.hex_a3.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_contOn_uM
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_00.hex_9a.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_e_mem
import Theorems.hex_45.hex_d0.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_uM_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
variable [Fintype ι]
namespace PositivityTheory.jumpWindows.CornerBlockIndex
theorem _root_.solution (hm : m + 1 < a) {U : Set (GL (Fin a) (ι → ℂ))} (hU : U ∈ 𝓝 (1 : GL (Fin a) (ι → ℂ))) :
    O ι hm ∩ uM hm ⁻¹' U ∈ 𝓝 (e ι hm) := by
  have hb : PositivityTheory.jumpWindows.CornerBlockIndex.O ι hm ∈ 𝓝 (PositivityTheory.jumpWindows.CornerBlockIndex.e ι hm) :=
    (PositivityTheory.jumpWindows.CornerBlockIndex.isOpen_O (ι := ι) hm).mem_nhds (PositivityTheory.jumpWindows.CornerBlockIndex.e_mem hm)
  refine Filter.inter_mem hb ?_
  have hc : ContinuousAt (PositivityTheory.jumpWindows.CornerBlockIndex.uM hm : PositivityTheory.jumpWindows.CornerBlockIndex.V ι a m → GL (Fin a) (ι → ℂ))
      (PositivityTheory.jumpWindows.CornerBlockIndex.e ι hm) :=
    (PositivityTheory.jumpWindows.CornerBlockIndex.contOn_uM hm).continuousAt hb
  apply hc.preimage_mem_nhds
  rw [PositivityTheory.jumpWindows.CornerBlockIndex.uM_e]
  exact hU
end PositivityTheory.jumpWindows.CornerBlockIndex
