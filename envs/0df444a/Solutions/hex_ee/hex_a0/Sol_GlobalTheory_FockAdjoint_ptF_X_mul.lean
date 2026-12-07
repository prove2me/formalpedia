-- Prove2me | solution 1 for GlobalTheory.FockAdjoint.ptF_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:05.476483+00:00
-- url     : https://prove2.me/submissions/0db98cd2-c418-4169-b5d5-61834a2d357d

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_APlusComm
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_ArchRec_DerFock_aPlus_comm
import Theorems.hex_b1.hex_d3.Thm_GlobalTheory_ArchRec_LieAtPlace_cart_isCartanInv
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_3d.hex_ee.Thm_GlobalTheory_CompactFockAction_cart_isCartanInv
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_FockIndep_aPlus_add
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_FockIndep_aPlus_smul
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FockIndep_pure_X_mul
import Theorems.hex_5e.hex_46.Thm_GlobalTheory_FockSubst_aPlus_add
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_FockSubst_aPlus_comm
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_FockSubst_aPlus_smul
import Theorems.hex_52.hex_5d.Thm_GlobalTheory_FockSubst_aPlus_th
import Theorems.hex_91.hex_bc.Thm_GlobalTheory_Ker_FockAlg_aPlus_add
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Ker_FockAlg_aPlus_comm
import Theorems.hex_8d.hex_85.Thm_GlobalTheory_Ker_FockAlg_aPlus_smul
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_Ker_FockAlg_aPlus_th
import Theorems.hex_fc.hex_fb.Thm_GlobalTheory_Ker_FockAlg_pure_X_mul
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
variable {V W : HSp D}
namespace GlobalTheory.FockAdjoint
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (A : Fr V) (B : Fr W) {g : WO V W → ℂ}
    (hg : IsThetaFunO ψ V W g) (Q : PolF D W.rank V.rank) (v : FVar D W.rank V.rank) :
    ptF ψ θ A B g (MvPolynomial.X v * Q) =
      aPlus (heisO ψ V W) θ v.1 (cplxO (A.cart v.1) (B.cart v.1)) (unitMap (A.onb v.1) (B.onb v.1) v.2.1 v.2.2)
        (ptF ψ θ A B g Q) := by
  unfold ptF pureTensorO
  refine GlobalTheory.Ker.FockAlg.pure_X_mul (P := IsThetaFunO ψ V W)
      (fun _ _ h h' => GlobalTheory.OrientedHeis.theta_add h h') (fun a _ h => GlobalTheory.OrientedHeis.theta_smul a h)
      (fun i _ h => ?_) (fun i j _ h => ?_) (fun i _ _ h h' => ?_) (fun i a _ h => ?_) hg Q v
  all_goals unfold aPlusAll
  · exact GlobalTheory.FockSubst.aPlus_th hψ hθ _ _ _ h
  · exact GlobalTheory.FockSubst.aPlus_comm hψ hθ i.1 _ (GlobalTheory.ArchRec.LieAtPlace.cart_isCartanInv A)
      (GlobalTheory.ArchRec.LieAtPlace.cart_isCartanInv B) j.1 _ h
  · exact GlobalTheory.FockSubst.aPlus_add hψ hθ _ _ _ h h'
  · exact GlobalTheory.FockSubst.aPlus_smul hψ hθ _ _ _ a h
end GlobalTheory.FockAdjoint
