-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.archEx_of_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:06:10.277468+00:00
-- url     : https://prove2.me/submissions/a1be6df5-e1a5-483a-9c85-72640afa1533

import Definitions.hex_5e.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchTop
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_fc.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchPlug
import Theorems.hex_55.hex_c4.Thm_PositivityTheory_RgBcC_wave_existence_speed_multiplicity
import Theorems.hex_82.hex_c5.Thm_PositivityTheory_Rg_BcB_CG_vcBridge
import Theorems.hex_ca.hex_1a.Thm_PositivityTheory_Rg_BcB_F_F0_archimedean_existence_of_compatibility


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
open PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.F.F0
theorem _root_.solution (hC : PositivityTheory.Rg.BcB.CG.CompatEx) : PositivityTheory.Rg.BcB.F.ArchEx :=
  archimedean_existence_of_compatibility hC vcBridge PositivityTheory.RgBcC.wave_existence_speed_multiplicity.2.2.1
end PositivityTheory.Rg.BcB.F.F0
