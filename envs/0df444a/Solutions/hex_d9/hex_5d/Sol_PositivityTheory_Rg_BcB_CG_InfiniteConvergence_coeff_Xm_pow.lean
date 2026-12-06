-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_Xm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:24.727676+00:00
-- url     : https://prove2.me/submissions/e0b8ccf4-5eae-497a-913a-f4cec7958233

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_ba.hex_11.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_natDegree_Xm_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence
namespace PositivityTheory.Rg.BcB.CG.InfiniteConvergence
theorem _root_.solution (m j : ℕ) : ((X - Polynomial.C (m : ℂ)) ^ j).coeff j = 1 := by
  have := ((monic_X_sub_C (m : ℂ)).pow j).coeff_natDegree
  rwa [natDegree_Xm_pow] at this
end PositivityTheory.Rg.BcB.CG.InfiniteConvergence
