-- Prove2me | Theorems.hex_13.hex_4b.Thm_PositivityTheory_RgBcC_lef_of_kChain
-- name    : PositivityTheory.RgBcC.lef_of_kChain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:24.605798+00:00
-- url     : https://prove2.me/theorems/134b7698-a18e-5aa7-8c6a-674bd38acafe
-- title:
--   Rg Bc C: lef of k Chain
-- statement:
--   The Rg Bc C construction uses the lef of k Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/LefOfKChain.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/LefOfKChain.lean#L6-L7

import Definitions.hex_5b.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefTop
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_9e.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefOfKChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC

theorem PositivityTheory.RgBcC.lef_of_kChain (hC : LfSt.KChain) : Lef := by sorry
