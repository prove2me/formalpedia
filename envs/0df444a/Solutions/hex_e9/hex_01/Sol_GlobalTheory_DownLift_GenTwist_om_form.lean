-- Prove2me | solution 1 for GlobalTheory.DownLift.GenTwist.om_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:19.438912+00:00
-- url     : https://prove2.me/submissions/73efc525-a407-4a09-9b53-26f9ad9e8359

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalTranslatesSpanPrescribedCoefficientStatement
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanTranslatesConjugateHalfTwistPlaceStatement
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanOfCoefficientSpanStatement
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlaceStatement
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductDatumThetaHasShapeAdjointPlaceStatement
import Definitions.hex_21.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeisenbergSpanPreservesTypeRelationsStatement
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnderEqOfConj
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Definitions.hex_cf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunctionsTwistPlace
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenTwist
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.DownLift.GenTwist
theorem _root_.solution {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO ψ S T χS χT om) {a : AE D} (ha : IsSplitIdem D a) {g : GA D S} {h : GA D T}
    (hg : SuppAt a S g) (hh : SuppAt a T h) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ ℓ, InvForm ψ S T a ℓ → ∀ f, IsThetaFunO ψ S T f → ∀ x,
      ℓ (heisO ψ S T (actO S T g h x) (om (g, h) f)) = s * ℓ (heisO ψ S T x f) := by
  obtain ⟨r, hr, H⟩ := hW.om_split a ha g h hg hh _ _ (GlobalTheory.VecInv.isDetAt_detAt a ha.1 S g)
    (GlobalTheory.VecInv.isDetAt_detAt a ha.1 T h)
  refine ⟨_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero (splitFacO χS χT
    (GlobalTheory.VecInv.detAt a ha.1 S g) (GlobalTheory.VecInv.detAt a ha.1 T h))), fun ℓ hℓ f hf x => ?_⟩
  rw [← hW.om_heis g h x f hf]
  exact H ℓ (fun u hu f hf => hℓ u hu f hf) _ (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hW.std hf x)
end GlobalTheory.DownLift.GenTwist
