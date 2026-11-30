-- Prove2me | solution 1 for GlobalTheory.T.seriesCoeffUniformlyContinuousInCoeffs_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:34:05.738261+00:00
-- url     : https://prove2.me/submissions/146b447f-fba5-41e6-a158-5e2ba6f7bef7

import Mathlib
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProof
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProofStatement
import Theorems.hex_96.hex_71.Thm_GlobalTheory_IsoTriv_contSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ContSt := by
  first | exact @GlobalTheory.IsoTriv.contSt_holds | exact GlobalTheory.IsoTriv.contSt_holds | (intros; apply GlobalTheory.IsoTriv.contSt_holds <;> assumption)
end _root_.GlobalTheory.T
