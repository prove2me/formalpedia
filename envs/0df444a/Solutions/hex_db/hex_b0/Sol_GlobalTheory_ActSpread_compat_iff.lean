-- Prove2me | solution 1 for GlobalTheory.ActSpread.compat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:19.265665+00:00
-- url     : https://prove2.me/submissions/3eead083-4764-42a5-a451-4db71b80cbfa

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OActSpreadFromDenseFibresAbelianScheme
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ActSpread
variable {O : Type} [CommRing O] {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {T : Scheme.{0}} {x : T ⟶ S} {G : Over T} [GrpObj G] {φ : G.left ⟶ A.left}
namespace GlobalTheory.ActSpread
theorem _root_.solution (hG : IsGrpPullback G A x φ) (u : G ⟶ G) (f : A ⟶ A) :
    u.left ≫ φ = φ ≫ f.left ↔
      pushHom hG G u = (Over.homMk φ hG.1.w : Over.mk (G.hom ≫ x) ⟶ A) ≫ f := by
  have hp : (pushHom hG G u).left = u.left ≫ φ := by
    rfl
  constructor
  · intro h
    ext1
    rw [hp, h]
    simp
  · intro h
    have h' := congrArg Over.Hom.left h
    rw [hp] at h'
    simpa using h'
end GlobalTheory.ActSpread
