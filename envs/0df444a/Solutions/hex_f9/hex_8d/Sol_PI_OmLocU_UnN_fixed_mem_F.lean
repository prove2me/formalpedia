-- Prove2me | solution 1 for PI.OmLocU.UnN.fixed_mem_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:18:45.79024+00:00
-- url     : https://prove2.me/submissions/c4fb6f8c-70ec-4008-8cbb-69ecb5a1d7d6

import Mathlib
import Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
import Definitions.hex_bb.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TwoNeZeroV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.UnN
theorem _root_.solution (hcm : IsCMExt F E σ) (e : E) (he : σ e = e) : ∃ f : F, algebraMap F E f = e := by
  obtain ⟨-, hE, hdeg, hconj⟩ := hcm
  by_contra hne
  have hbot : e ∉ (⊥ : IntermediateField F E) := by
    intro hmem
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hmem
    exact hne ⟨f, hf⟩
  have hint : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have htop : (IntermediateField.adjoin F {e}) = ⊤ := by
    have hd : Module.finrank F (IntermediateField.adjoin F {e}) ∣ 2 := by
      have := IntermediateField.finrank_dvd_of_le_right (K := F) (le_top : (IntermediateField.adjoin F {e}) ≤ ⊤)
      rwa [IntermediateField.finrank_top', hdeg] at this
    have h1 : Module.finrank F (IntermediateField.adjoin F {e}) ≠ 1 := by
      rw [Ne, IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff]
      exact hbot
    have h22 : Module.finrank F (IntermediateField.adjoin F {e}) = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · exact absurd h h1
      · exact h
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [h22, IntermediateField.finrank_top', hdeg]
  have hfix : ∀ x : E, σ x = x := by
    intro x
    have hx : x ∈ Algebra.adjoin F ({e} : Set E) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop]
      trivial
    have hle : Algebra.adjoin F ({e} : Set E) ≤ AlgHom.equalizer σ (AlgHom.id F E) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact he
    exact hle hx
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
  apply NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (hE.isComplex w)
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have h := hconj w.embedding x
  rw [hfix] at h
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, starRingEnd_apply, ← h]
end PI.OmLocU.UnN
