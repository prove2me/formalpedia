-- Prove2me | solution 2 for GlobalTheory.ThetaAllChar.continuous_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:46.855519+00:00
-- url     : https://prove2.me/submissions/35c8469a-83b3-4a29-8626-be715c373a9d

import Mathlib
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaAllChar
theorem _root_.solution (hc : Continuous ψ) (γ : WO S T) : Continuous (chi ψ S T γ) := by
  have h := GlobalTheory.FinTranslate.continuous_symplOH S T γ
  have h2 : Continuous fun x : WO S T => symplOH S T x γ + symplOH S T x γ := h.add h
  unfold chi
  exact hc.comp h2
end GlobalTheory.ThetaAllChar
