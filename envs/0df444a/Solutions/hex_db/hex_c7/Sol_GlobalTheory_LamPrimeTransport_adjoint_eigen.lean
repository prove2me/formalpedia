-- Prove2me | solution 1 for GlobalTheory.LamPrimeTransport.adjoint_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:37.554658+00:00
-- url     : https://prove2.me/submissions/401cb2c1-4220-4cd0-acc9-85943fc62e19

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestriction
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterConjugate
import Definitions.hex_4f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateLiftLinearIsometry
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThGEquiv
import Definitions.hex_03.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GWEqChiSmul
import Definitions.hex_a6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtVMemLevSubVOfLift
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_30.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LambdaPrimeEqLambdaThree
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.LamPrimeTransport
namespace GlobalTheory.LamPrimeTransport
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (Θ : E →ₗ[ℂ] F) (S : E →ₗ[ℂ] E) (U : F →ₗ[ℂ] F) (hS : ∀ x, ‖S x‖ = ‖x‖) (hU : ∀ x, ‖U x‖ = ‖x‖)
    (hΘ : ∀ x, Θ (S x) = U (Θ x)) {c : ℂ} {w : F} (hw : U w = c • w) :
    S (LinearMap.adjoint Θ w) = c • LinearMap.adjoint Θ w := by
  let Si : E →ₗᵢ[ℂ] E := { toLinearMap := S, norm_map' := hS }
  let Ui : F →ₗᵢ[ℂ] F := { toLinearMap := U, norm_map' := hU }
  have hsurj : Function.Surjective S := LinearMap.injective_iff_surjective.mp Si.injective
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y', rfl⟩ := hsurj y
  have h1 : ⟪S (LinearMap.adjoint Θ w), S y'⟫_ℂ = ⟪LinearMap.adjoint Θ w, y'⟫_ℂ := Si.inner_map_map _ _
  have h2 : ⟪U w, U (Θ y')⟫_ℂ = ⟪w, Θ y'⟫_ℂ := Ui.inner_map_map _ _
  rw [inner_smul_left, h1, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, hΘ, ← h2, hw,
    inner_smul_left]
end GlobalTheory.LamPrimeTransport
