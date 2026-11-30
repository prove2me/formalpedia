-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeSectionAlgebra.some_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:25.012128+00:00
-- url     : https://prove2.me/submissions/3b031e6c-e7f4-43f3-8e7d-0f11d101a3a9

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeSectionAlgebra
namespace PositivityTheory.Xgn.LatticeSectionAlgebra
theorem _root_.solution {Ω : Type} [Field Ω] (A : Subring Ω) [IsLocalRing A] {k : ℕ} (c g : Fin k → Ω)
    (hc : ∀ l, c l ∈ A) (hg : ∀ l, g l ∈ A) (h : ∑ l, c l * g l = 1) :
    ∃ l, (g l)⁻¹ ∈ A ∧ g l ≠ 0 := by
  by_contra hne
  have hm : ∀ l, (⟨g l, hg l⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    intro l
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : g l * (b : Ω) = 1 := by simpa using congrArg Subtype.val hb
    refine hne ⟨l, ?_, left_ne_zero_of_mul_eq_one hb'⟩
    rw [inv_eq_of_mul_eq_one_right hb']
    exact b.2
  have h1 : (∑ l, (⟨c l, hc l⟩ : A) * ⟨g l, hg l⟩) ∈ IsLocalRing.maximalIdeal A :=
    Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hm l)
  have h2 : (∑ l, (⟨c l, hc l⟩ : A) * ⟨g l, hg l⟩) = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    simpa using h
  rw [h2] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)
end PositivityTheory.Xgn.LatticeSectionAlgebra
