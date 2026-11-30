-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.sum_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:04:05.151702+00:00
-- url     : https://prove2.me/submissions/6cdb5392-f052-4c69-929b-af9d75f72020

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution {G : Type} [AddCommGroup G] [Fintype G] (φ : G → ℂ) (hφ : ∀ x y, φ (x + y) = φ x * φ y)
    (h0 : φ 0 = 1) (Z : AddSubgroup G) [DecidablePred (· ∈ Z)] :
    ∃ t : ℝ, 0 ≤ t ∧ (∑ Y, if Y ∈ Z then φ Y else 0) = t ∧ ((∀ Y ∈ Z, φ Y = 1) → 0 < t) := by
  by_cases h : ∀ Y ∈ Z, φ Y = 1
  · refine ⟨((Finset.univ.filter (· ∈ Z)).card : ℝ), by positivity, ?_, fun _ => ?_⟩
    · rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun Y hY => h Y (Finset.mem_filter.mp hY).2)]
      simp
    · exact_mod_cast Finset.card_pos.mpr ⟨0, by simp [Z.zero_mem]⟩
  · push_neg at h
    obtain ⟨y, hy, hy1⟩ := h
    refine ⟨0, le_rfl, ?_, fun h' => absurd (h' y hy) hy1⟩
    set S := ∑ Y, if Y ∈ Z then φ Y else 0 with hS
    have : S = φ y * S := by
      rw [hS, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (-y)) _ _ fun Y => ?_
      have hm : (-y + Y ∈ Z) ↔ Y ∈ Z := by
        rw [AddSubgroup.add_mem_cancel_left Z (Z.neg_mem hy)]
      simp only [Equiv.coe_addLeft, hm]
      split_ifs
      · rw [← hφ]; simp
      · simp
    have h2 : (1 - φ y) * S = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3).symm hy1
    · simpa using h3
end GlobalTheory.CompanionTheory.Jp.Pos
