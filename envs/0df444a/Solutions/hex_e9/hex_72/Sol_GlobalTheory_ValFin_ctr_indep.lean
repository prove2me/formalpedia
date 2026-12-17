-- Prove2me | solution 1 for GlobalTheory.ValFin.ctr_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:50:36.805971+00:00
-- url     : https://prove2.me/submissions/53904ece-7b9c-4468-aa9b-136de88f919c

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFlatMapIndepUnfoldingStepStatement
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacuaStatement
import Definitions.hex_1a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContractionStatement
import Definitions.hex_58.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedDataEqKernelDataAtLevelStatement
import Definitions.hex_3a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawDoubleStepFiniteIntegralCollapseTwistPlaceBis
import Definitions.hex_80.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegrandVacuumFormBasePointsStatement
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormalizedHaarPairAtFinitePlacesStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_d3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProduct
import Definitions.hex_40.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOfVanishOnFock
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFinite
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFiniteIntegralsDoubleStepValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_55.hex_7a.Thm_GlobalTheory_T_theta_flatMap_indep_unfoldingStep
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ValFin
variable {D : D7}
namespace GlobalTheory.ValFin
theorem _root_.solution (c : Comm D) (j σ : ℕ) (h : j + 2 * (σ + 1) + 2 = D.R.m)
    (s₁ s₁' : StepBF c.ψ (c.B j (σ + 1) h) (c.J j (σ + 1) h))
    (s₂ s₂' : StepFB c.ψ (c.J j (σ + 1) h) (c.B (j + 1 + 1) σ (idx_step h)))
    (Ψ₁ : WO (c.V j) (c.V (j + 1)) → ℂ) (Ψ₂ : WO (c.V (j + 1)) (c.V (j + 1 + 1)) → ℂ)
    (h₁ : IsThetaFunO c.ψ _ _ Ψ₁) (h₂ : IsThetaFunO c.ψ _ _ Ψ₂) :
    c.ctr j σ h s₁ s₂ Ψ₁ Ψ₂ = c.ctr j σ h s₁' s₂' Ψ₁ Ψ₂ := by
  unfold Comm.ctr
  rw [(GlobalTheory.T.theta_flatMap_indep_unfoldingStep D c.ψ).1 _ _ _ s₁ s₁' Ψ₁ h₁, (GlobalTheory.T.theta_flatMap_indep_unfoldingStep D c.ψ).2 _ _ _ s₂ s₂' Ψ₂ h₂]
end GlobalTheory.ValFin
