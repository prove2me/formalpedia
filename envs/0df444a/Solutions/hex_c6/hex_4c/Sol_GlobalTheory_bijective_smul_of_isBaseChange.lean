-- Prove2me | solution 1 for GlobalTheory.bijective_smul_of_isBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:31.542008+00:00
-- url     : https://prove2.me/submissions/0f3b7dca-8b0c-4e34-b214-0f1c40a572b3

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_bijective_toSpanSingleton_of_isBaseChange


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    {j : M →ₗ[A] N} (hj : IsBaseChange B j) {e : M} (he : Function.Bijective fun a : A => a • e) :
    Function.Bijective fun b : B => b • j e := by
  let φ : A ≃ₗ[A] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M e) he
  have : Module.Invertible A M := .congr φ
  refine bijective_toSpanSingleton_of_isBaseChange φ.symm.toLinearMap e j hj ?_
  have : φ.symm e = 1 := φ.symm_apply_eq.2 (one_smul A e).symm
  rw [LinearEquiv.coe_coe, this, map_one]
  exact isUnit_one
end GlobalTheory
