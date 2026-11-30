-- Prove2me | solution 1 for GlobalTheory.EvenTriv.Compat.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:03.909447+00:00
-- url     : https://prove2.me/submissions/13e294f5-ecb9-4918-983e-372366f8d6f5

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
namespace GlobalTheory.EvenTriv
namespace Compat
theorem _root_.solution {θ₁ : A₁ → A₁ → A₁ → U} {sy₁ : A₁ → U} {w : A₁ → A₁} {u₁ : A₁ → U}
    (h : Compat θ₁ sy₁ id w u₁) (β : A →* A₁) (a b : B →* A) (hw : ∀ x, w (β (a x)) = β (b x)) (W : A → U)
    {θ : A → A → A → U} {sy : A → U} {u : B → U}
    (hθ : ∀ p q r, θ₁ (β p) (β q) (β r) * W (p * q) * W (p * r) * W (q * r) * W 1 =
      W (p * q * r) * W p * W q * W r * θ p q r)
    (hs : ∀ p, sy₁ (β p) * W p = W p⁻¹ * sy p)
    (hu : ∀ x, u₁ (β (a x)) = W (a x * b x) * W (a x) ^ (-2 : ℤ) * (W (b x))⁻¹ * W 1 ^ (2 : ℤ) * u x) :
    Compat θ sy a b u := by
  have hθ' : ∀ p q r, θ₁ (β p) (β q) (β r) = W (p * q * r) * W p * W q * W r * θ p q r *
      (W (p * q) * W (p * r) * W (q * r) * W 1)⁻¹ := fun p q r =>
    eq_mul_inv_of_mul_eq (by rw [← hθ]; simp only [_root_.mul_assoc])
  have hs' : ∀ p, sy₁ (β p) = W p⁻¹ * sy p * (W p)⁻¹ := fun p => eq_mul_inv_of_mul_eq (hs p)
  constructor
  · intro x y v
    have e := h.cube (β (a x)) (β (a y)) (β (a v))
    simp only [id, hw, ← map_mul β, hθ'] at e
    simp only [← map_mul a, hu] at e
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [map_mul a, map_mul b] at e'
    generalize a x = p, a y = q, a v = r, b x = p', b y = q', b v = r' at e' ⊢
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ← _root_.mul_assoc] at e' ⊢
    linear_combination (norm := abel) e'
  · intro x
    have e := h.even (β (a x))
    simp only [id, hw, ← map_inv β, hθ', hs'] at e
    simp only [← map_inv a, hu] at e
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [map_inv a, map_inv b] at e'
    generalize a x = p, b x = p' at e' ⊢
    have n₁ : p⁻¹ * p' * p'⁻¹ = p⁻¹ := mul_inv_cancel_right _ _
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow, n₁, mul_inv_cancel, _root_.one_mul, mul_comm p p'] at e' ⊢
    linear_combination (norm := abel) e'
end Compat
end GlobalTheory.EvenTriv
