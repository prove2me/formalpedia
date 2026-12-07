-- Prove2me | solution 1 for GlobalTheory.LieFock.uM_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:36.13898+00:00
-- url     : https://prove2.me/submissions/f2fa7d8f-75d1-4021-9fd6-efd4fbb21f49

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Theorems.hex_59.hex_b1.Thm_GlobalTheory_LieFock_blk_vecL
import Theorems.hex_59.hex_84.Thm_GlobalTheory_LieFock_single_eq_vecL
import Theorems.hex_a8.hex_45.Thm_GlobalTheory_LieFock_fr_det
import Theorems.hex_1e.hex_23.Thm_GlobalTheory_DefLift_Gen_blk_vecL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators Complex
open scoped Classical Real ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} (A : Fr V) (B : Fr W)
namespace GlobalTheory.LieFock
theorem _root_.solution (τ : D.what₂.Tau) (i : Fin W.rank) (j : Fin V.rank) : uM A B *ᵥ Pi.single ((i, j), τ) 1 =
    vecL (Pi.single τ (unitMap (A.onb τ) (B.onb τ) i j) : D.what₂.Tau → Matrix (Fin W.rank) (Fin V.rank) ℂ) := by
  rw [single_eq_vecL, uM, blk_vecL, unitMap, Fr.onb, Fr.onb, nonsing_inv_nonsing_inv _ (fr_det A τ)]
end GlobalTheory.LieFock
