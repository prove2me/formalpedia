-- Prove2me | solution 1 for GlobalTheory.Published.rayClassFieldMaximalSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:56:17.344933+00:00
-- url     : https://prove2.me/submissions/1a6f5f50-ae95-41b0-9552-af0948c62754

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Theorems.hex_08.hex_1b.Thm_GlobalTheory_RayMaximal_closure_isFrob_eq_top
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_RayMaximal_range_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : RayClassFieldMaximalSt := by
  intro K L L' _ _ _ _ _ _ _ _ _ _ 𝔪 hm h h'
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : L' →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField i
  let e' := AlgEquiv.ofInjectiveField j
  have : IsGalois K i.fieldRange := IsGalois.of_algEquiv e
  have : IsGalois K j.fieldRange := IsGalois.of_algEquiv e'
  have : FiniteDimensional K i.fieldRange := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K j.fieldRange := e'.toLinearEquiv.finiteDimensional
  let M : IntermediateField K (AlgebraicClosure K) := i.fieldRange ⊔ j.fieldRange
  have : IsGalois K M := {}
  have : NumberField M := NumberField.of_module_finite K M
  let i' : L →ₐ[K] M := (IntermediateField.inclusion le_sup_left).comp e.toAlgHom
  let j' : L' →ₐ[K] M := (IntermediateField.inclusion le_sup_right).comp e'.toAlgHom
  let _ := i'.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (i'.commutes x).symm
  have : IsScalarTower K L' M := IsScalarTower.of_algebraMap_eq fun x => (j'.commutes x).symm
  have hle := GlobalTheory.RayMaximal.range_le (GlobalTheory.RayMaximal.closure_isFrob_eq_top M hm) h h'
  exact ⟨(AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M)).symm.toAlgHom.comp
    ((IntermediateField.inclusion hle).comp (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L' M)).toAlgHom)⟩
end GlobalTheory.Published
