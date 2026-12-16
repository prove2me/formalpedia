-- Prove2me | solution 1 for GlobalTheory.T.kernelClassSums_carry_chainComplexForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:00:01.87847+00:00
-- url     : https://prove2.me/submissions/14aff198-0abf-42e7-a69d-68b5316dfd79

import Mathlib
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexForms
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_83.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexFormsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_e3.hex_4f.Thm_GlobalTheory_KFiClose_kFi_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.KerJ Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ColSide t → FormsPin t → OrbitPlaces.KFi D ex.tw := by
  first | exact @GlobalTheory.KFiClose.kFi_of_tie | exact GlobalTheory.KFiClose.kFi_of_tie | (intros; apply GlobalTheory.KFiClose.kFi_of_tie <;> assumption)
end _root_.GlobalTheory.T
