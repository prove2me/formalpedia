-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_finset_apart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:02.816411+00:00
-- url     : https://prove2.me/submissions/bcefd925-3425-4a7a-9f97-b3359057b62c

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.MainNotions
open NumberField Formalism.BasicNotions
private theorem portHelpercceaa6baae69 (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by
  have hI : (Ideal.span {((p : ℕ) : 𝓞 E)} : Ideal (𝓞 E)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine (Ideal.finite_factors hI).subset ?_
  intro v hv
  show v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv
end Formalism.MainNotions
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}

theorem solution (B : Finset (PlE D.host)) :
    ∃ B' : Finset (PlE D.host), ∀ Q, Disjoint Q B' → Apart Q B := by
  have h : (⋃ P' ∈ (B : Set (PlE D.host)), placesOver D.host.E (Ideal.absNorm P'.asIdeal)).Finite :=
    B.finite_toSet.biUnion fun P' _ => Formalism.MainNotions.portHelpercceaa6baae69 _ _ (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P'.ne_bot)
  refine ⟨h.toFinset, fun Q hQ P hP P' hP' p hp hh => Finset.disjoint_left.1 hQ hP ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine Set.mem_biUnion hP' ?_
  have h1 : Ideal.absNorm P'.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 D.host.E) := by
    have h2 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hh.2)
    rwa [Ideal.absNorm_span_natCast] at h2
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp).1 h1
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact P'.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hn)
  show ((Ideal.absNorm P'.asIdeal : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
  rw [hn, Nat.cast_pow]
  exact Ideal.pow_mem_of_mem _ hh.1 _ (Nat.pos_of_ne_zero hn0)
