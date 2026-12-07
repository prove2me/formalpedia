-- Prove2me | solution 1 for GlobalTheory.RawLift.FockCoef.smooth_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:03.891421+00:00
-- url     : https://prove2.me/submissions/4caa6e66-d99e-4f0f-952c-aecfd299cb5c

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_db.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeValuesKilledByLoweringPart
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMovPair
import Definitions.hex_8a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicTypeAtExtremalOfKEquivariantLoweringK
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_8b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsModelHolomorphicIntegralExtremalWeight
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicity
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2MatrixCoeffBoundedHolomorphicFormEqExtremalVec
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockCoefficientExtremalEqDiscreteSeries
import Theorems.hex_c2.hex_ee.Thm_GlobalTheory_RawLift_FockCoef_continuous_coef
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_InertTrivial_exists_gen
import Theorems.hex_c7.hex_9a.Thm_GlobalTheory_Ker_HatLat_exists_gen
import Theorems.hex_57.hex_38.Thm_GlobalTheory_Mem_DerClosed_mem_smFun_of_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.FockCoef
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {θ : InfFam D} {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.RawLift.FockCoef
theorem _root_.solution (hom : IsWeilDatumO ψ S T χS χT om) (hc : IsCovolOne (ratL T S) μ 𝓕) (hθ : IsInfFam θ)
    {a b : WO S T → ℂ} (ha : IsThetaFunO ψ S T a) (hb : IsThetaFunO ψ S T b) :
    GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.IsSmoothFn T θ fun g => thetaIP μ 𝓕 a (om (1, g) b) := by
  refine GlobalTheory.Mem.DerClosed.mem_smFun_of_closed D θ hθ T
    {φ | ∃ b, IsThetaFunO ψ S T b ∧ φ = fun g => thetaIP μ 𝓕 a (om (1, g) b)} ?_ ?_ _ ⟨b, hb, rfl⟩
  · rintro φ ⟨b, hb, rfl⟩
    exact continuous_coef hom hc ha hb
  · rintro φ ⟨b, hb, rfl⟩ τ X hX
    obtain ⟨L, hL⟩ := exists_gen hom hθ τ hX
    exact ⟨_, ⟨L b, (hL b hb).1, rfl⟩, hasDerivAt_coef hom hc hθ hX ha hb (hL b hb).1 ((hL b hb).2 1)⟩
end GlobalTheory.RawLift.FockCoef
