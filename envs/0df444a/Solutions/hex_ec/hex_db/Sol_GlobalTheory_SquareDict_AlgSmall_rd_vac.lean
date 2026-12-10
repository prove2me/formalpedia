-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.rd_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:18:17.75289+00:00
-- url     : https://prove2.me/submissions/5af17eb1-a7e8-42c1-9378-fc2077033e3e

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_SquareDict_AlgSmall_rd_theta
import Theorems.hex_a9.hex_eb.Thm_GlobalTheory_SquareDict_AlgSmall_dRho_rd
import Theorems.hex_65.hex_6d.Thm_GlobalTheory_SquareDict_AlgSmall_cdag_cplx_neg
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
namespace GlobalTheory.SquareDict.AlgSmall
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (A : Fr S) (B : Fr V) {g : WO (negSp V) S → ℂ}
    (hg : IsVacF ψ θ (negFr B) A g) : IsVacF ψ θ A B (rd S V g) := by
  refine ⟨rd_theta hψ hg.1, fun τ w => ?_⟩
  have h0 := hg.2 τ (cdag (negSp V) S τ w)
  unfold annih at h0 ⊢
  rw [dRho_rd hψ hθ, dRho_rd hψ hθ, cdag_cplx_neg]
  funext x
  exact congrFun h0 (adjO (negSp V) S x)
end GlobalTheory.SquareDict.AlgSmall
