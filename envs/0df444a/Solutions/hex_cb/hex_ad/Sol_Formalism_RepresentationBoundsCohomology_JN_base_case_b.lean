-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.base_case_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:32:42.988422+00:00
-- url     : https://prove2.me/submissions/8efd3e09-5553-43fe-97d2-40944964ea24

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Theorems.hex_14.hex_5a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_facts_holds
import Theorems.hex_1e.hex_1a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_wach_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatBaseB := by
  intro ℓ _ A _ _ S hℓ
  obtain ⟨-, h2, h3⟩ := base_wach_holds ℤ_[ℓ] A S
  obtain ⟨⟨tX, hX⟩, ⟨tQ, hQ⟩, -, -, -, -⟩ := base_facts_holds ℤ_[ℓ] A S
  have hs0 : S.s ≠ 0 := by have := S.hs; omega
  have hu1 : S.u - 1 = (ℓ : ℤ_[ℓ]) ^ S.s * S.c₀ := by simp [HidaSetting.u, hℓ]
  refine ⟨hℓ, S.φ_X, h2, h3, S.hs, fun h => S.hs2 (hℓ.trans h), ?_, ?_, ?_, ?_⟩
  · have h1 : IsUnit (S.u + -((ℓ : ℤ_[ℓ]) ^ S.s * S.c₀)) := by
      rw [← hu1]; simp
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h1 with h | h
    · exact h
    · exfalso
      have h' : IsUnit ((ℓ : ℤ_[ℓ]) ^ S.s * S.c₀) := by simpa using h
      have h'' := isUnit_of_mul_isUnit_left h'
      exact PadicInt.prime_p.not_isUnit ((isUnit_pow_iff hs0).1 h'')
  · intro hc
    rw [hu1, PadicInt.valuation_p_pow_mul _ _ hc.ne_zero]
    obtain ⟨d, hd⟩ := hc.exists_right_inv
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have := PadicInt.valuation_mul hc.ne_zero hd0
    rw [hd, PadicInt.valuation_one] at this
    omega
  · show S.Q ∈ mI S
    rw [hQ, hX]
    refine (mI S).add_mem (Ideal.subset_span (by simp)) ?_
    rw [mul_assoc]
    exact (mI S).mul_mem_right _ (Ideal.subset_span (by simp))
  · intro a ha
    show S.φ a ∈ mI S
    have : mI S ≤ (mI S).comap (S.φ : A →+* A) := by
      unfold mI
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · show (S.φ : A →+* A) (S.ℓ : A) ∈ Ideal.span {(S.ℓ : A), S.π}
        rw [map_natCast]
        exact Ideal.subset_span (by simp)
      · show S.φ S.π ∈ Ideal.span {(S.ℓ : A), S.π}
        rw [S.φπ, HidaSetting.one_add_pow_sub_one]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact this ha
end Formalism.RepresentationBoundsCohomology.JN
