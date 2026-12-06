-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.isTheta_scale
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:25:06.396785+00:00
-- url     : https://prove2.me/submissions/d1edebc4-ef8d-46c7-9d78-2cdecc0d6a7e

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
import Theorems.hex_34.hex_72.Thm_GlobalTheory_FinTranslate_symplOH_smul_left
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_FinTranslate_symplOH_smul_right
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ThetaAllChar_smul_mem_ratL
import Theorems.hex_50.hex_9c.Thm_P2M_GlobalTheory_ThetaAllChar_continuous_smul__5eecef017cca
import Theorems.hex_1c.hex_a3.Thm_P2M_GlobalTheory_ThetaAllChar_smul_fin__22ba720d4838
import Theorems.hex_5d.hex_9c.Thm_P2M_GlobalTheory_ThetaAllChar_smul_real__f47ca103ac32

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
theorem solution (b : D.host.F) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO (ψ.mulShift (algebraMap D.host.F (AF D.host.F) (b * b))) S T
      fun w => f (algebraMap D.host.F (AF D.host.F) b • w) := by
  have key : ∀ x y : WO S T, symplOH S T (algebraMap D.host.F (AF D.host.F) b • x)
      (algebraMap D.host.F (AF D.host.F) b • y) = algebraMap D.host.F (AF D.host.F) (b * b) * symplOH S T x y := by
    intro x y
    rw [GlobalTheory.FinTranslate.symplOH_smul_left, GlobalTheory.FinTranslate.symplOH_smul_right, map_mul, mul_assoc]
  refine ⟨fun γ w => ?_, ?_, hf.cont.comp (continuous_smul' _), fun k L hL h0 w => ?_⟩
  · obtain ⟨γ', h'⟩ := smul_mem_ratL (S := S) (T := T) b (γ := ratW T S γ) ⟨γ, rfl⟩
    have h'' : ratW T S γ' = algebraMap D.host.F (AF D.host.F) b • ratW T S γ := h'
    have := hf.quasi γ' (algebraMap D.host.F (AF D.host.F) b • w)
    rw [h'', key] at this
    rw [smul_add, AddChar.mulShift_apply, mul_neg]
    exact this
  · obtain ⟨U, hU, h1⟩ := hf.level
    refine ⟨U.comap (DistribSMul.toAddMonoidHom (WO S T) (algebraMap D.host.F (AF D.host.F) b)),
      hU.preimage (continuous_smul' _), fun u hu h0 => ?_⟩
    funext w
    have := congrFun (h1 _ hu (smul_fin' _ h0)) (algebraMap D.host.F (AF D.host.F) b • w)
    rw [heisO] at this ⊢
    rw [smul_add, AddChar.mulShift_apply, ← key]
    exact this
  · have := hf.smooth k ((DistribSMul.toAddMonoidHom (WO S T) (algebraMap D.host.F (AF D.host.F) b)).comp L)
      ((continuous_smul' _).comp hL) (fun t => smul_real' _ (h0 t)) (algebraMap D.host.F (AF D.host.F) b • w)
    simp only [smul_add]
    exact this
