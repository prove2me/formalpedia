-- Prove2me | solution 1 for GlobalTheory.T.gluing_of_connectedness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:27.601488+00:00
-- url     : https://prove2.me/submissions/e8fb2a16-1a3d-4a74-bc0e-583de8337831

import Mathlib
import Definitions.hex_55.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectedness
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectednessStatement
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_FlatModel_glueSt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConnSt → GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ → GlueSt := by
  first | exact @GlobalTheory.FlatModel.glueSt_of | exact GlobalTheory.FlatModel.glueSt_of | (intros; apply GlobalTheory.FlatModel.glueSt_of <;> assumption)
end _root_.GlobalTheory.T
