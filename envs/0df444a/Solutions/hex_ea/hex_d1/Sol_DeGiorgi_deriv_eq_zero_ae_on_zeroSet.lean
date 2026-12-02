-- Prove2me | solution 1 for DeGiorgi.deriv_eq_zero_ae_on_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:57:36.413411+00:00
-- url     : https://prove2.me/submissions/70b46fc9-daf5-41c5-bd44-8e28a84a9d5b

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Theorems.hex_3c.hex_c7.Thm_DeGiorgi_deriv_ne_zero_implies_isolated_zero
import Theorems.hex_2a.hex_00.Thm_DeGiorgi_countable_isolated

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {f : ℝ → ℝ}
    (hf_diff : ∀ᵐ x, HasDerivAt f (deriv f x) x) :
    ∀ᵐ x, f x = 0 → deriv f x = 0 := by
  rw [ae_iff]
  have heq : {x | ¬(f x = 0 → deriv f x = 0)} = {x | f x = 0 ∧ deriv f x ≠ 0} := by
    ext x; simp only [mem_setOf_eq, Classical.not_imp, ne_eq]
  rw [heq]
  rw [ae_iff] at hf_diff
  apply le_antisymm _ bot_le
  calc volume {x | f x = 0 ∧ deriv f x ≠ 0}
      ≤ volume ({x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} ∪
                {x | ¬HasDerivAt f (deriv f x) x}) := by
        apply measure_mono; intro x ⟨hfx, hdx⟩
        by_cases h : HasDerivAt f (deriv f x) x
        · left; exact ⟨hfx, hdx, h⟩
        · right; exact h
    _ ≤ volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} +
        volume {x | ¬HasDerivAt f (deriv f x) x} := measure_union_le _ _
    _ ≤ volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} + 0 := by
        gcongr; exact hf_diff.le
    _ = volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} := add_zero _
    _ ≤ 0 := by
        -- Every such point is isolated in {f = 0}
        have hsub : {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} ⊆
            {x ∈ {x | f x = 0} | ∃ ε > 0, ∀ y ∈ {x | f x = 0}, dist y x < ε → y = x} := by
          intro x ⟨hfx, hdx, hd⟩
          refine ⟨hfx, ?_⟩
          obtain ⟨δ, hδ, hiso⟩ := deriv_ne_zero_implies_isolated_zero hd hfx hdx
          exact ⟨δ, hδ, fun y hy hyd => by
            by_contra hne
            exact hiso (y - x) (by rwa [abs_pos, sub_ne_zero])
              (by rwa [Real.dist_eq] at hyd) (by rwa [add_sub_cancel])⟩
        calc volume _ ≤ volume _ := measure_mono hsub
          _ = 0 := (countable_isolated _).measure_zero _
end DeGiorgi
