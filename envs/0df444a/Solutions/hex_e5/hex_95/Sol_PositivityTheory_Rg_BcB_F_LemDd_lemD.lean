-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LemDd.lemD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:23.460084+00:00
-- url     : https://prove2.me/submissions/7bca9249-f304-4c8e-958a-cd250b2e76b8

import Definitions.hex_22.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfUniq
import Definitions.hex_1f.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfPartsHolds
import Definitions.hex_11.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_PairNe
import Definitions.hex_b9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PLemD
import Theorems.hex_d2.hex_77.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfUniq_holds
import Theorems.hex_19.hex_2a.Thm_PositivityTheory_Rg_BcB_F_LemDd_Tw_InfParts_holds
import Theorems.hex_51.hex_3e.Thm_PositivityTheory_Rg_BcB_F_LemDd_lemD_of
import Theorems.hex_c3.hex_9f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_InfTreeP_infTree_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Rg.BcB.F.LemDd
theorem _root_.solution : PositivityTheory.Rg.BcB.F.LemDd.LemD :=
  PositivityTheory.Rg.BcB.F.LemDd.lemD_of PositivityTheory.Rg.BcB.F.LemDd.InfUniq_holds PositivityTheory.Rg.BcB.F.LemDd.Tw.InfParts_holds
    PositivityTheory.Rg.BcB.SpectralAccumulation.InfTreeP.infTree_holds
end PositivityTheory.Rg.BcB.F.LemDd
