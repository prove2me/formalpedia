-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RatFibreAvoid_exists_poly_mem_span_e97d524062d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:39.231384+00:00
-- url     : https://prove2.me/submissions/8ec3335a-88d5-4230-a8af-90bf4a7a72ed

import Mathlib
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_2e.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PRatFibreAvoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory ComplexSets
open GroundTheory.Heights₂.Heights.RatFibreAvoid
namespace GroundTheory.Heights₂.Heights.RatFibreAvoid
theorem _root_.solution {L : Type} [CommRing L] [IsDomain L] [Algebra ℂ L] {d : ℕ}
    (htr : Algebra.trdeg ℂ L ≤ d) (t : Fin d → L) {g : L} (hg : g ≠ 0) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧ aeval t h ∈ Ideal.span {g} := by
  by_cases ht : AlgebraicIndependent ℂ t
  · have hgalg : IsAlgebraic (Algebra.adjoin ℂ (Set.range t)) g := by
      by_contra hna
      have hind := (AlgebraicIndependent.option_iff (x := t) (a := g)).2 ⟨ht, hna⟩
      have hle := le_trans hind.cardinalMk_le_trdeg htr
      rw [Cardinal.mk_option, Cardinal.mk_fin] at hle
      have : ((d + 1 : ℕ) : Cardinal.{0}) ≤ d := by exact_mod_cast hle
      have := Nat.cast_le.1 this
      omega
    have hne := Ideal.comap_ne_bot_of_algebraic_mem (R := Algebra.adjoin ℂ (Set.range t)) hg (Ideal.mem_span_singleton_self g) hgalg
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨h, hh⟩ : ∃ h, aeval (R := ℂ) t h = (s : L) := by
      have key : ∀ v ∈ Algebra.adjoin ℂ (Set.range t), ∃ h, aeval (R := ℂ) t h = v := by
        intro v hv
        rw [Algebra.adjoin_range_eq_range_aeval] at hv
        exact (AlgHom.mem_range _).1 hv
      exact key _ s.2
    refine ⟨h, ?_, ?_⟩
    · rintro rfl
      apply hs0
      ext
      simpa using hh.symm
    · rw [hh]
      exact Ideal.mem_comap.1 hs
  · rw [algebraicIndependent_iff] at ht
    push Not at ht
    obtain ⟨h, h0, hne⟩ := ht
    exact ⟨h, hne, by rw [h0]; exact zero_mem _⟩
end GroundTheory.Heights₂.Heights.RatFibreAvoid
