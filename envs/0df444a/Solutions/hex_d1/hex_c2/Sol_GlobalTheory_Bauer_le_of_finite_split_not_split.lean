-- Prove2me | solution 1 for GlobalTheory.Bauer.le_of_finite_split_not_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:28.30813+00:00
-- url     : https://prove2.me/submissions/501c27e3-8494-48e4-ba78-da70d9eb7028

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_31.hex_29.Thm_GlobalTheory_Bauer_ncard_eq_ncard_primesOver
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_Bauer_finrank_le_one_of_generate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer
namespace GlobalTheory.Bauer
theorem _root_.solution :
    ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (R M : IntermediateField K Ω) [NumberField R] [NumberField M] [IsGalois K R], {𝔭 : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm 𝔭.asIdeal).Prime ∧ {Q : HeightOneSpectrum (𝓞 R) | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 R)) = 𝔭.asIdeal}.ncard = Module.finrank K R ∧ ¬ {Q : HeightOneSpectrum (𝓞 M) | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal}.ncard = Module.finrank K M}.Finite → M ≤ R := by
  intro K Ω _ _ _ _ R M _ _ _ hfin
  let T : IntermediateField K Ω := R ⊔ M
  haveI : NumberField T := NumberField.of_module_finite K T
  letI : Algebra R T := (IntermediateField.inclusion (le_sup_left : R ≤ T)).toRingHom.toAlgebra
  letI : Algebra M T := (IntermediateField.inclusion (le_sup_right : M ≤ T)).toRingHom.toAlgebra
  haveI : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K M T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : Module.finrank R T ≤ 1 := by
    refine finrank_le_one_of_generate K R M T ?_ _ hfin ?_
    · intro N _ _ φ ψ hR hM
      refine IntermediateField.algHom_ext_of_eq_adjoin K (IntermediateField.sup_def R M) ?_
      rintro x (hx | hx)
      · exact hR ⟨x, hx⟩
      · exact hM ⟨x, hx⟩
    · intro p hp hpp hR
      rw [← ncard_eq_ncard_primesOver] at hR ⊢
      by_contra hM
      exact hp ⟨hpp, hR, hM⟩
  have h2 : Module.finrank K T ≤ Module.finrank K R := by
    haveI : Module.Free R T := Module.Free.of_divisionRing R T
    rw [← Module.finrank_mul_finrank K R T]
    exact mul_le_of_le_one_right' h1
  have h3 : R = T := IntermediateField.eq_of_le_of_finrank_le le_sup_left h2
  exact h3 ▸ (le_sup_right : M ≤ T)
end GlobalTheory.Bauer
