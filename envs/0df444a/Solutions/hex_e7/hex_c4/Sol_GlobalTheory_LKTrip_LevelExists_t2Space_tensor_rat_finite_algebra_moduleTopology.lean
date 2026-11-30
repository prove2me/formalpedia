-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.t2Space_tensor_rat_finite_algebra_moduleTopology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:31.05768+00:00
-- url     : https://prove2.me/submissions/7e0166eb-bc2a-42a5-9b1f-e444a8a596db

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution [T2Space R] (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    @T2Space (R ⊗[ℚ] A) (moduleTopology R (R ⊗[ℚ] A)) := by
  letI : TopologicalSpace (R ⊗[ℚ] A) := moduleTopology R (R ⊗[ℚ] A)
  haveI : IsModuleTopology R (R ⊗[ℚ] A) := ⟨rfl⟩
  set bS := Algebra.TensorProduct.basis R (Module.finBasis ℚ A)
  exact T2Space.of_injective_continuous bS.equivFun.injective
    (IsModuleTopology.continuous_of_linearMap bS.equivFun.toLinearMap)
end GlobalTheory.LKTrip.LevelExists
