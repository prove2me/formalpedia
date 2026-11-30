-- Prove2me | solution 1 for GlobalTheory.TameSurj.ram_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:39.488038+00:00
-- url     : https://prove2.me/submissions/3e5b60ec-c602-4b9a-af78-7e99971d7420

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_a8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfInteger
import Definitions.hex_45.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRoot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameSurj
open Ideal
namespace GlobalTheory.TameSurj
theorem _root_.solution : ∀ {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] (P : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal] (m : ℕ) (ϖ : 𝓞 E), ϖ ∉ P.asIdeal ^ 2 → ∀ π : 𝓞 L, π ∈ Q → π ^ m = algebraMap (𝓞 E) (𝓞 L) ϖ → m ≤ Q.ramificationIdx (𝓞 E) := by
  intro E L _ _ _ _ _ P Q _ _ m ϖ hϖ2 π hπQ hπm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
  haveI : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQ0
  have hunder : ∀ y : 𝓞 E, algebraMap (𝓞 E) (𝓞 L) y ∈ Q ↔ y ∈ P.asIdeal := fun y => by
    rw [Ideal.over_def Q P.asIdeal, Ideal.mem_under]
  have hϖP : ϖ ∈ P.asIdeal := (hunder ϖ).mp (hπm ▸ Q.pow_mem_of_mem hπQ m hm)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hϖP)
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply hϖ2
    have h2 : span {ϖ} ≤ P.asIdeal ^ 2 := by
      rw [hJ, pow_two]
      exact Ideal.mul_mono_right h
    exact h2 (Ideal.mem_span_singleton_self ϖ)
  obtain ⟨s, hsJ, hsP⟩ := SetLike.not_le_iff_exists.mp hJP
  have hprim : (Q ^ m).IsPrimary := by
    apply Ideal.isPrimary_of_isMaximal_radical
    rw [Ideal.radical_pow Q hm.ne', (inferInstance : Q.IsPrime).radical]
    infer_instance
  have hle : P.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)) ≤ Q ^ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have hxs : x * s ∈ span {ϖ} := hJ ▸ Ideal.mul_mem_mul hx hsJ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxs
    have hmem : algebraMap (𝓞 E) (𝓞 L) x * algebraMap (𝓞 E) (𝓞 L) s ∈ Q ^ m := by
      rw [← map_mul, ← hc, map_mul, ← hπm]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hπQ m)
    rcases (Ideal.isPrimary_iff.mp hprim).2 hmem with h | h
    · exact h
    · exfalso
      rw [Ideal.radical_pow Q hm.ne', (inferInstance : Q.IsPrime).radical] at h
      exact hsP ((hunder s).mp h)
  have hp : P.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot P.ne_bot
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P.asIdeal Q hp]
  apply FiniteMultiplicity.le_multiplicity_of_pow_dvd
  · exact FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr (inferInstance : Q.IsPrime).ne_top) hp
  · exact Ideal.dvd_iff_le.mpr hle
end GlobalTheory.TameSurj
