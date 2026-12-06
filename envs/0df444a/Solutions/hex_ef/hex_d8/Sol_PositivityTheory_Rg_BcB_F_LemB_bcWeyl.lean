-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LemB.bcWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:59.238183+00:00
-- url     : https://prove2.me/submissions/c0211b9f-c15f-49aa-a0af-28fbe8d92ee3

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Definitions.hex_b8.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_BcWeyl
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemB
namespace PositivityTheory.Rg.BcB.F.LemB
theorem _root_.solution : BcWeyl := fun _ _ _ h => GlobalTheory.LGrp.bcParam_of_weylConj h
end PositivityTheory.Rg.BcB.F.LemB
