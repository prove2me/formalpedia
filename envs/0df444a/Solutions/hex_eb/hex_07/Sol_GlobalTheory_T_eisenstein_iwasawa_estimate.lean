-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_iwasawa_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:36.3676+00:00
-- url     : https://prove2.me/submissions/332be346-52ec-4d43-a72d-09142e47e7a9

import Mathlib
import Definitions.hex_a6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinIwasawaEstimate
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_88.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinIwasawaEstimateStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_00.hex_f6.Thm_GlobalTheory_CompanionTheory_SwEisIwa_eIwa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.SwEis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EIwa := by
  first | exact @GlobalTheory.CompanionTheory.SwEisIwa.eIwa | exact GlobalTheory.CompanionTheory.SwEisIwa.eIwa | (intros; apply GlobalTheory.CompanionTheory.SwEisIwa.eIwa <;> assumption)
end _root_.GlobalTheory.T
