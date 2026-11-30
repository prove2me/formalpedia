-- Prove2me | solution 1 for GlobalTheory.GlobProj.conv_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:05.791642+00:00
-- url     : https://prove2.me/submissions/abf269f9-2cd5-41df-95ed-01f2b40d182d

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDeStatement
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjAbsHolds
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_ea.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProof
import Theorems.hex_c2.hex_2e.Thm_GlobalTheory_GlobProj_weak_integral_prod
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_RightRegFund_rightReg_unitary_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GlobProj
namespace GlobalTheory.GlobProj
theorem _root_.solution (B : RowsAut) (a : B.I.Ginf → ℂ) (P : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund)
    (ha : Integrable a (muInf B.I)) (hP : IsOpOf (muInf B.I) (fun g => B.R (g, 1)) a P) :
    B.I.IsRConv B.μf B.fund B.R (fun x => a x.1 * B.e x.2) (P.comp B.Re) ∧
      ∀ T, B.I.IsRConv B.μf B.fund B.R (fun x => a x.1 * B.e x.2) T → T = P.comp B.Re := by
  obtain ⟨-, hmul, hnorm, hcont, -⟩ := GlobalTheory.RightRegFund.rightReg_unitary_continuous B
  haveI : SFinite (muInf B.I) := by unfold muInf; infer_instance
  have hE := B.Re_spec
  have key : ∀ x y : B.I.L2 B.μf B.fund, ⟪x, (P.comp B.Re) y⟫_ℂ =
      ∫ g, (fun z : B.I.GA => a z.1 * B.e z.2) g * ⟪x, B.R g y⟫_ℂ ∂(B.I.muA B.μf) := by
    intro x y
    have hm : AEStronglyMeasurable (fun z => ⟪x, B.R z y⟫_ℂ) ((muInf B.I).prod B.μf) :=
      (continuous_const.inner (hcont y)).aestronglyMeasurable
    exact weak_integral_prod (muInf B.I) B.μf B.R (fun g => B.R (g, 1)) (fun k => B.R (1, k))
      (fun g k => by rw [← hmul, Prod.mk_mul_mk, mul_one, one_mul]) (fun z v => hnorm z v)
      a B.e ha hE.1 P B.Re hP.2 hE.2 x y hm
  have hint : Integrable (fun z : B.I.GA => a z.1 * B.e z.2) (B.I.muA B.μf) := ha.mul_prod hE.1
  refine ⟨⟨hint, key⟩, fun T hT => ?_⟩
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [hT.2, key]
end GlobalTheory.GlobProj
