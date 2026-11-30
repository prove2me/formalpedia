-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.secDer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:34.318052+00:00
-- url     : https://prove2.me/submissions/37477cb3-da2d-4cc4-ad50-90578be39cb1

import Mathlib
import Definitions.hex_94.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerF
import Definitions.hex_83.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerT
import Theorems.hex_22.hex_62.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_mR_nG
import Theorems.hex_9c.hex_78.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_cont_nG
import Theorems.hex_c9.hex_dc.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_nG_zero
import Theorems.hex_87.hex_3a.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_mR_mG
import Theorems.hex_9a.hex_13.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_cont_mG
import Theorems.hex_e8.hex_9e.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_mG_zero
import Theorems.hex_69.hex_c6.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_unif_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt.SD
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (hN : NDer) (hM : MDer) : SecDer := by
  intro m n ε c t p q e sL ρ hL R _ y H hH
  refine ⟨⟨nG hH, unif_family (sL R) (sL (DN ε t H R)) (hL.cont R) (hL.cont _) (nG hH) (cont_nG hH) (nG_zero hH)
    (fun g hg s => hN m n ε c t p q e sL ρ hL R H hH (nG hH) (mR_nG hH) g hg s) y⟩,
    ⟨mG hH, unif_family (sL R) (sL (DM ε c H R)) (hL.cont R) (hL.cont _) (mG hH) (cont_mG hH) (mG_zero hH)
    (fun g hg s => hM m n ε c t p q e sL ρ hL R H hH (mG hH) (mR_mG hH) g hg s) y⟩⟩
end PositivityTheory.Rg.Sw.AbsSt
