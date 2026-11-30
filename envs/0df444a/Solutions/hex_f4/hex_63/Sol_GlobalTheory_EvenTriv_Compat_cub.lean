-- Prove2me | solution 1 for GlobalTheory.EvenTriv.Compat.cub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:46:15.780403+00:00
-- url     : https://prove2.me/submissions/db5da3bf-fc69-45dc-98f2-d8e387b620f0

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
variable {A B A₁ U : Type} [CommGroup A] [CommGroup B] [CommGroup A₁] [CommGroup U]
variable {θ : A → A → A → U} {sy : A → U} (a b : B →* A) {u : B → U} {s : B → A → U}
namespace GlobalTheory.EvenTriv
namespace Compat
theorem _root_.solution (h : Compat θ sy a b u) (l₁ : ∀ t t' p, s (t * t') p = θ (a t) (a t') p * s t p * s t' p)
    (l₂ : ∀ t p q, s t (p * q) = θ (a t) p q * s t p * s t q) {σ : B → U} (hσ : ∀ x, σ x = s x (b x) * (u x)⁻¹)
    (x y v : B) : σ (x * y * v) * σ x * σ y * σ v = θ (a x) (a y) (a v) * σ (x * y) * σ (x * v) * σ (y * v) := by
  have e' := congrArg Additive.ofMul (h.cube x y v)
  apply Additive.ofMul.injective
  simp only [hσ, l₁]
  simp only [map_mul a, map_mul b, l₂, ofMul_mul, ofMul_inv] at e' ⊢
  linear_combination (norm := abel) e'
end Compat
end GlobalTheory.EvenTriv
