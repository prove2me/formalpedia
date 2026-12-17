-- Prove2me | solution 1 for GlobalTheory.T.pointwise_of_tate_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:57.683467+00:00
-- url     : https://prove2.me/submissions/22a144f8-08b5-4341-99dd-6c8ea3892225

import Mathlib
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBound
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBoundStatement
import Theorems.hex_24.hex_8e.Thm_GlobalTheory_FlatModel_ptSt_of_steps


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → TateSt → ValueSt → BoundSt → PtSt := by
  first | exact @GlobalTheory.FlatModel.ptSt_of_steps | exact GlobalTheory.FlatModel.ptSt_of_steps | (intros; apply GlobalTheory.FlatModel.ptSt_of_steps <;> assumption)
end _root_.GlobalTheory.T
