-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.mem_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:24.442689+00:00
-- url     : https://prove2.me/submissions/fe995f96-8e65-4977-867e-1e3559189209

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution (ϖ : O) (g f : O⟦X⟧) (k : ℕ) :
    f ∈ Ideal.span {C ϖ ^ k, g} ↔ (k : ℕ∞) ≤ cont ϖ g f := by
  show f ∈ Ideal.span {C ϖ ^ k, g} ↔
    (k : ℕ∞) ≤ ⨆ (j : ℕ) (_ : f ∈ Ideal.span {C ϖ ^ j, g}), (j : ℕ∞)
  constructor
  · intro h
    exact le_iSup₂ (f := fun (j : ℕ) (_ : f ∈ Ideal.span {C ϖ ^ j, g}) => (j : ℕ∞)) k h
  · intro h
    by_contra hf
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hf
      have h1 : C ϖ ^ 0 ∈ Ideal.span {C ϖ ^ 0, g} := Ideal.subset_span (by simp)
      have h2 := Ideal.mul_mem_left _ f h1
      rwa [pow_zero, mul_one] at h2
    have hle : (⨆ (j : ℕ) (_ : f ∈ Ideal.span {C ϖ ^ j, g}), (j : ℕ∞)) ≤ ((k - 1 : ℕ) : ℕ∞) := by
      apply iSup₂_le
      intro j hj
      have hjk : j < k := by
        by_contra hjk
        push_neg at hjk
        apply hf
        have hsub : Ideal.span {C ϖ ^ j, g} ≤ Ideal.span {C ϖ ^ k, g} := by
          rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          refine ⟨?_, Ideal.subset_span (by simp)⟩
          rw [show C ϖ ^ j = C ϖ ^ (j - k) * C ϖ ^ k by rw [← pow_add, Nat.sub_add_cancel hjk]]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        exact hsub hj
      exact_mod_cast (by omega : j ≤ k - 1)
    have hlt : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : k - 1 < k)
    exact absurd (lt_of_le_of_lt hle hlt) (not_lt.2 h)
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
