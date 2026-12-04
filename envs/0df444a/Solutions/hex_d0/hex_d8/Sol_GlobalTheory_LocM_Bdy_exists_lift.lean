-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:54:50.151005+00:00
-- url     : https://prove2.me/submissions/099f20d8-63d3-4412-8276-809f31423a3f

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable (R : Type) [CommRing R] [IsDomain R]
variable {R}
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution [IsIntegrallyClosed R] {X : Type} [AddCommGroup X] [Module.Finite ℤ X] (b : X → X → Cls R)
    (h₁ : ∀ a a' c, b (a + a') c = b a c * b a' c) (h₂ : ∀ a c, b a c = b c a) :
    ∃ t : X → X → (FractionRing R)ˣ, (∀ a c, (t a c : Cls R) = b a c) ∧ (∀ a a' c, t (a + a') c = t a c * t a' c) ∧
      ∀ a c a' c', b a c = b a' c' → t a c = t a' c' := by
  let B₀ : X →+ X →+ Additive (Cls R) := AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun c => Additive.ofMul (b a c))
    (fun c c' => by rw [h₂, h₁, h₂ c, h₂ c']; rfl)) (fun a a' => AddMonoidHom.ext fun c => by
      show Additive.ofMul (b (a + a') c) = Additive.ofMul (b a c) + Additive.ofMul (b a' c)
      rw [h₁]; rfl)
  let B : TensorProduct ℤ X X →ₗ[ℤ] Additive (Cls R) := TensorProduct.lift
    ((AddMonoidHom.toIntLinearMap ((addMonoidHomLequivInt ℤ).toAddEquiv.toAddMonoidHom.comp B₀)))
  have hB : ∀ a c, B (a ⊗ₜ c) = Additive.ofMul (b a c) := fun a c => rfl
  let q : Additive (FractionRing R)ˣ →ₗ[ℤ] Additive (Cls R) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' (intUnits R))).toIntLinearMap
  have hq : Function.Surjective q := fun c => QuotientGroup.mk_surjective (Additive.toMul c)
  have : Module.Finite ℤ (TensorProduct ℤ X X) := Module.Finite.tensorProduct ℤ X X
  have : Module.Finite ℤ (LinearMap.range B) := Module.Finite.range B
  have : Module.Free ℤ (LinearMap.range B) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.range B).subtype hq
  refine ⟨fun a c => Additive.toMul (s (B.rangeRestrict (a ⊗ₜ c))), fun a c => ?_, fun a a' c => ?_, fun a c a' c' h => ?_⟩
  · exact congrArg Additive.toMul (LinearMap.congr_fun hs (B.rangeRestrict (a ⊗ₜ c)))
  · beta_reduce
    rw [TensorProduct.add_tmul, map_add, map_add]; rfl
  · have : B.rangeRestrict (a ⊗ₜ c) = B.rangeRestrict (a' ⊗ₜ c') := Subtype.ext (by
      show B _ = B _
      rw [hB, hB, h])
    simp only [this]
end GlobalTheory.LocM.Bdy
