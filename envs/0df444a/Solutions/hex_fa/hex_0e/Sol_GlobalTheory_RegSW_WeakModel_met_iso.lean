-- Prove2me | solution 1 for GlobalTheory.RegSW.WeakModel.met_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:03.350196+00:00
-- url     : https://prove2.me/submissions/2ca06a0b-5a05-4cc9-881f-d20bdc2e69bc

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
import Theorems.hex_80.hex_29.Thm_GlobalTheory_RegSW_WeakModel_met_of
import Theorems.hex_d1.hex_06.Thm_GlobalTheory_RegSW_WeakModel_isAniso_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_c7.hex_ad.Thm_GlobalTheory_Doubling_sigOK_hsum
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_OrthSumSp_hypSp_sigOK
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_OrthSumSp_posSp_sigOK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.OrthSumSp (posSp hypSp hypSumDec posSp_sigOK hypSp_sigOK)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.WeakModel
variable {D : D7}
namespace GlobalTheory.RegSW.WeakModel
theorem _root_.solution (h : FirstTermWeak) (D : D7) :
    Met (posSp D 4) (hsum (hsum (posSp D 1) (hypSp D 1)) (hypSp D 1)) (hsum (posSp D 1) (hypSp D 1)) :=
  met_of h _ _ _ 1 (hypSumDec D _ 1) (posSp_sigOK D 4)
    (sigOK_hsum (sigOK_hsum (posSp_sigOK D 1) (hypSp_sigOK D 1)) (hypSp_sigOK D 1)) rfl
    (by show 1 + (1 + 1) < 1 + (1 + 1) + (1 + 1); omega) (by show 0 < 1 + (1 + 1); omega)
    (.inr ⟨_, 1, hypSumDec D _ 1, isAniso_pos D 1, Nat.one_pos⟩)
end GlobalTheory.RegSW.WeakModel
