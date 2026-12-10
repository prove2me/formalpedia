-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.aPlus_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:18:16.025331+00:00
-- url     : https://prove2.me/submissions/9faabf92-de14-4255-8fb8-835ef38e6f93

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
import Theorems.hex_a9.hex_eb.Thm_GlobalTheory_SquareDict_AlgSmall_dRho_rd
import Theorems.hex_65.hex_6d.Thm_GlobalTheory_SquareDict_AlgSmall_cdag_cplx_neg
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (A : Fr S) (B : Fr V) (τ : D.what₂.Tau)
    (w : Matrix (Fin V.rank) (Fin S.rank) ℂ) (g : WO (negSp V) S → ℂ) :
    aPlus (heisO ψ S V) θ τ (cplxO (A.cart τ) (B.cart τ)) w (rd S V g) =
      rd S V (aPlus (heisO ψ (negSp V) S) θ τ (cplxO ((negFr B).cart τ) (A.cart τ)) (cdag (negSp V) S τ w) g) := by
  unfold aPlus crea
  rw [dRho_rd hψ hθ, dRho_rd hψ hθ, cdag_cplx_neg]
  rfl
end GlobalTheory.SquareDict.AlgSmall
