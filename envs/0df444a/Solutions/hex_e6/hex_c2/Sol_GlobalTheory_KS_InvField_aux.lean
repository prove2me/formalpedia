-- Prove2me | solution 1 for GlobalTheory.KS.InvField.aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T21:18:24.05147+00:00
-- url     : https://prove2.me/submissions/2f4779c2-cc2d-49fc-81bc-202223bdf8a1

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_a8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructureStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Theorems.hex_c0.hex_2e.Thm_GlobalTheory_KS_InvField_pbT_pbT
import Theorems.hex_82.hex_fc.Thm_GlobalTheory_KS_InvField_pbT_id
import Theorems.hex_39.hex_34.Thm_GlobalTheory_KS_InvField_pbT_eq_app
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_KS_InvField_constFn_spMap
import Theorems.hex_61.hex_bd.Thm_GlobalTheory_KS_InvField_constFn_mul
import Theorems.hex_d3.hex_d8.Thm_GlobalTheory_KS_InvField_constFn_zero
import Theorems.hex_d6.hex_96.Thm_GlobalTheory_KS_pbT_add
import Theorems.hex_6c.hex_46.Thm_GlobalTheory_KS_pbT_constFn
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_KS_pbT_mul
import Theorems.hex_f2.hex_83.Thm_GlobalTheory_KS_pbT_rsT
import Theorems.hex_d3.hex_02.Thm_GlobalTheory_KS_pbT_zero
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_KS_rsT_add
import Theorems.hex_bb.hex_4d.Thm_GlobalTheory_KS_rsT_constFn
import Theorems.hex_fd.hex_bd.Thm_GlobalTheory_KS_rsT_mul
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_KS_rsT_pbT
import Theorems.hex_1e.hex_e5.Thm_GlobalTheory_T_const_thickening_field_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.InvField
namespace GlobalTheory.KS.InvField
theorem _root_.solution {K : Type} [Field K] {Y Y' : Scheme.{0}} (q : Y ⟶ Sp K) (π : Y' ⟶ Sp (DualNumber K)) (ρ T : Y' ⟶ Y)
    (j : Y ⟶ Y') (hp : IsPullback ρ π q (spMap (algebraMap K (DualNumber K)))) (hρ : j ≫ ρ = 𝟙 Y)
    (hπ : j ≫ π = q ≫ (spMap (TrivSqZeroExt.fstHom K K K).toRingHom)) (hT : j ≫ T = 𝟙 Y) (hq : T ≫ q = ρ ≫ q)
    (P : (∀ W : Y.Opens, Γ(Y, W) → Γ(Y, W)) → Prop)
    (hP : ∀ dd, P dd ↔ ∀ (W : Y.Opens) (f : Γ(Y, W)), pbT T f (ρ ⁻¹ᵁ W) =
      pbT ρ f (ρ ⁻¹ᵁ W) + constFn π _ DualNumber.eps * pbT ρ (dd W f) (ρ ⁻¹ᵁ W)) :
    (∃ dd, P dd) ∧ ∀ dd, P dd → (∀ W f f', dd W (f + f') = dd W f + dd W f') ∧ (∀ W f f', dd W (f * f') = f * dd W f' + f' * dd W f) ∧ (∀ W W' (f : Γ(Y, W)), W' ≤ W → dd W' (rsT f W') = rsT (dd W f) W') ∧ (∀ W a, dd W (constFn q W a) = 0) ∧ ∀ dd', P dd' → dd' = dd := by
  obtain ⟨hO, -, hex⟩ := GlobalTheory.T.const_thickening_field_structure K Y Y' q π ρ j hp hρ hπ
  have hTW : ∀ W : Y.Opens, ρ ⁻¹ᵁ W ≤ T ⁻¹ᵁ W := fun W => by
    have := hO (T ⁻¹ᵁ W)
    rw [← Scheme.Hom.comp_preimage j T, hT, Scheme.Hom.id_preimage] at this
    exact this.le
  have hjW : ∀ W : Y.Opens, W ≤ j ⁻¹ᵁ (ρ ⁻¹ᵁ W) := fun W => by
    rw [← Scheme.Hom.comp_preimage, hρ, Scheme.Hom.id_preimage]
  have uniq : ∀ (W : Y.Opens) (a b b' : Γ(Y, W)),
      pbT ρ a (ρ ⁻¹ᵁ W) + constFn π _ DualNumber.eps * pbT ρ b (ρ ⁻¹ᵁ W) =
      pbT ρ a (ρ ⁻¹ᵁ W) + constFn π _ DualNumber.eps * pbT ρ b' (ρ ⁻¹ᵁ W) → b = b' := by
    intro W a b b' h
    simp only [pbT_eq_app] at h
    have := (hex W _).unique (y₁ := (a, b)) (y₂ := (a, b')) rfl h
    exact congrArg Prod.snd this
  have hee : ∀ O, constFn π O DualNumber.eps * constFn π O DualNumber.eps = 0 := fun O => by
    rw [← constFn_mul, DualNumber.eps_mul_eps, constFn_zero]
  refine ⟨?_, fun dd hd => ?_⟩
  · choose ab hab using fun W (f : Γ(Y, W)) => (hex W (pbT T f (ρ ⁻¹ᵁ W))).exists
    refine ⟨fun W f => (ab W f).2, (hP _).2 fun W f => ?_⟩
    have h := hab W f
    rw [← pbT_eq_app, ← pbT_eq_app] at h
    have h' := congrArg (fun s => pbT j s W) h
    simp only [pbT_add, pbT_mul] at h'
    rw [pbT_pbT j T (hTW W) (hjW W), pbT_pbT j ρ le_rfl (hjW W), hT, hρ, pbT_id, pbT_id,
      pbT_constFn π j (hjW W), hπ, constFn_spMap] at h'
    have e : (TrivSqZeroExt.fstHom K K K).toRingHom DualNumber.eps = 0 := by simp
    rw [e, constFn_zero, zero_mul, add_zero] at h'
    rw [h, ← h']
  · have hd' := (hP _).1 hd
    refine ⟨fun W f f' => uniq W (f + f') _ _ ?_, fun W f f' => uniq W (f * f') _ _ ?_,
      fun W W' f h => uniq W' (rsT f W') _ _ ?_, fun W a => uniq W (constFn q W a) _ _ ?_, fun dd' hd₁ => ?_⟩
    · rw [← hd', pbT_add, hd', hd', pbT_add, pbT_add]; ring
    · rw [← hd', pbT_mul, hd', hd', pbT_add, pbT_mul, pbT_mul, pbT_mul]
      linear_combination (pbT ρ (dd W f) (ρ ⁻¹ᵁ W) * pbT ρ (dd W f') (ρ ⁻¹ᵁ W)) * hee (ρ ⁻¹ᵁ W)
    · have h1 : ρ ⁻¹ᵁ W' ≤ ρ ⁻¹ᵁ W := ρ.preimage_mono h
      rw [← hd', pbT_rsT T h (hTW W'), pbT_rsT ρ h le_rfl, pbT_rsT ρ h le_rfl, ← rsT_pbT T (hTW W) h1, hd',
        rsT_add, rsT_mul, rsT_pbT ρ le_rfl h1, rsT_pbT ρ le_rfl h1, rsT_constFn π h1]
    · rw [← hd', pbT_constFn q T (hTW W), pbT_constFn q ρ le_rfl, hq, pbT_zero, mul_zero, add_zero]
    · funext W f
      exact uniq W f _ _ (((hP _).1 hd₁ W f).symm.trans (hd' W f))
end GlobalTheory.KS.InvField
