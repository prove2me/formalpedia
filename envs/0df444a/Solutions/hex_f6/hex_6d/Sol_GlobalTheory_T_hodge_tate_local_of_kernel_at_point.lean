-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_local_of_kernel_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:26.842281+00:00
-- url     : https://prove2.me/submissions/e15b3085-2546-4148-9d30-b9f4ee7621b2

import Mathlib
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPoint
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_2c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPointStatement
import Theorems.hex_8e.hex_6e.Thm_GlobalTheory_FlatModel_htLocSt_of_hodgeTateKernel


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → HTLocSt := by
  first | exact @GlobalTheory.FlatModel.htLocSt_of_hodgeTateKernel | exact GlobalTheory.FlatModel.htLocSt_of_hodgeTateKernel | (intros; apply GlobalTheory.FlatModel.htLocSt_of_hodgeTateKernel <;> assumption)
end _root_.GlobalTheory.T
