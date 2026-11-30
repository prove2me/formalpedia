-- Prove2me | solution 1 for CompanionTheory.PlaceDict.frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:31.905822+00:00
-- url     : https://prove2.me/submissions/3d686202-d80e-4abb-96ee-6e042d41d7ab

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
import Theorems.hex_cb.hex_91.Thm_CompanionTheory_PlaceDict_val_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable (E)
namespace CompanionTheory.PlaceDict
theorem _root_.solution [Algebra.IsAlgebraic E Ω] (A : ValuationSubring Ω) {x : Ω} (hx : x ∈ A) :
    ∃ b s : 𝓞 Ω, s ∉ cen A ∧ x * s = b := by
  obtain ⟨F, hF, y, rfl⟩ : ∃ F : IntermediateField E Ω, FiniteDimensional E F ∧ ∃ y : F, algebraMap F Ω y = x :=
    ⟨E⟮x⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), ⟨x, mem_adjoin_simple_self E x⟩, rfl⟩
  have : NumberField F := NumberField.of_module_finite E _
  let i : 𝓞 F →+* 𝓞 Ω := algebraMap _ _
  have hi : ∀ n : 𝓞 F, ((i n : 𝓞 Ω) : Ω) = algebraMap F Ω (algebraMap (𝓞 F) F n) := fun _ => rfl
  by_cases hP : (cen A).comap i = ⊥
  · obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
    have hd0 := nonZeroDivisors.ne_zero hd
    refine ⟨i n, i d, fun h => hd0 ((Submodule.mem_bot _).1 (hP ▸ (Ideal.mem_comap.2 h))), ?_⟩
    have hd' : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd0
    rw [hi, hi, ← map_mul, ← e, div_mul_cancel₀ _ hd']
  · let v : HeightOneSpectrum (𝓞 F) := ⟨(cen A).comap i, inferInstance, hP⟩
    obtain ⟨n, d, h | h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := F) y
    · refine ⟨i n, i d, d.2, ?_⟩
      rw [hi, hi, ← map_mul, h]
    · have e : algebraMap F Ω y * (i n : 𝓞 Ω) = (i d : 𝓞 Ω) := by
        rw [hi, hi, ← map_mul, h]
      refine ⟨i d, i n, fun hn => ?_, e⟩
      have h1 : A.valuation ((i d : 𝓞 Ω) : Ω) = 1 := val_eq_one d.2
      rw [← e, map_mul] at h1
      exact absurd h1 (mul_lt_one_of_nonneg_of_lt_one_right ((A.valuation_le_one_iff _).2 hx) zero_le hn).ne
end CompanionTheory.PlaceDict
