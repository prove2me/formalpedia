-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.anti_ded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:03.164639+00:00
-- url     : https://prove2.me/submissions/7c26a9a5-6de7-4d5c-8dab-c3b9ebe32416

import Mathlib
import Definitions.hex_f4.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGDiff
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
import Theorems.hex_e8.hex_18.Thm_PositivityTheory_UnitarySelfGeneration_anti_avoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {B : Type} [CommRing B] [IsDedekindDomain B] (σ : B ≃+* B) (hσ : ∀ x, σ (σ x) = x)
    (I : Ideal B) (hI0 : I ≠ ⊥)
    (hI : ∀ x ∈ I, σ x ∈ I) (hspan : Ideal.span (Set.range fun x : B => x - σ x) = ⊤)
    (p : B) (hp : p ≠ 0) : ∃ x ∈ I, ∀ P : Ideal B, P.IsMaximal → p ∈ P → x - σ x ∉ P * I := by
  classical
  have hspan0 : Ideal.span {p} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hp
  have hI0' : I ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot]
    exact hI0
  have hT : ∀ P ∈ (Ideal.finite_factors hspan0).toFinset.image
      (fun v : IsDedekindDomain.HeightOneSpectrum B => v.asIdeal), P.IsMaximal ∧ ¬ I ≤ P * I := by
    intro P hP
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨v.isMaximal, fun hle => ?_⟩
    have heq : v.asIdeal * I = ⊤ * I := by
      rw [Ideal.top_mul]
      exact le_antisymm (Ideal.mul_le.mpr fun r _ s hs => I.mul_mem_left r hs) hle
    exact v.isMaximal.ne_top (mul_right_cancel₀ hI0' heq)
  obtain ⟨x, hxI, hx⟩ :=
    PositivityTheory.UnitarySelfGeneration.anti_avoid σ hσ I hI hspan _ hT
  refine ⟨x, hxI, fun P hPmax hpP => hx P ?_⟩
  have hPbot : P ≠ ⊥ := fun h => hp (by rw [h] at hpP; exact Ideal.mem_bot.mp hpP)
  refine Finset.mem_image.mpr ⟨⟨P, hPmax.isPrime, hPbot⟩, ?_, rfl⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_span_singleton]
  exact hpP
end PositivityTheory.UnitarySelfGeneration
