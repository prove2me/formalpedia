-- Prove2me | solution 1 for GlobalTheory.DualIndex.relIndex_span_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:10.716366+00:00
-- url     : https://prove2.me/submissions/fa521226-d463-414b-940e-091900eeb66c

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
import Theorems.hex_0c.hex_4a.Thm_GlobalTheory_DualIndex_span_eq_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualIndex
variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (B : LinearMap.BilinForm F V)
namespace GlobalTheory.DualIndex
theorem _root_.solution {n : ℕ} (b c : Module.Basis (Fin n) F V)
    (h : Submodule.span (𝓞 F) (Set.range b) ≤ Submodule.span (𝓞 F) (Set.range c)) :
    (((Submodule.span (𝓞 F) (Set.range b)).toAddSubgroup.relIndex
      (Submodule.span (𝓞 F) (Set.range c)).toAddSubgroup : ℕ) : ℚ) =
      |Algebra.norm ℚ (c.det b)| := by
  classical
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  haveI : IsScalarTower ℚ F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : Module.Free F V := Module.Free.of_basis b
  rw [AddSubgroup.relIndex_eq_abs_det _ _ h _ _ (span_eq_closure b) (span_eq_closure c)]
  set f : V →ₗ[F] V := (c.equiv b (Equiv.refl _)).toLinearMap with hf
  have h1 : (b : Fin n → V) = f ∘ c := by ext i; simp [hf]
  have h2 : (((integralBasis F).smulTower b : Module.Basis _ ℚ V) : _ → V) =
      (f.restrictScalars ℚ) ∘ ((integralBasis F).smulTower c) := by
    ext ⟨i, j⟩
    simp only [Function.comp_apply, Module.Basis.smulTower_apply, LinearMap.restrictScalars_apply,
      map_smul]
    rw [h1]; rfl
  rw [h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_restrictScalars]
  conv_rhs => rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
end GlobalTheory.DualIndex
