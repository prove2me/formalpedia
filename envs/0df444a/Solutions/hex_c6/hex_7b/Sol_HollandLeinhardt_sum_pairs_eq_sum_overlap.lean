-- Prove2me | solution 1 for HollandLeinhardt.sum_pairs_eq_sum_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:36:22.06202+00:00
-- url     : https://prove2.me/submissions/d7743bf0-07f3-410f-8ce4-24060a694ed8

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem
import Theorems.hex_47.hex_e1.Thm_HollandLeinhardt_card_pairsWith

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

end Indicators

lemma card_mul_pbarj (j : ℕ) (u v : ι) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
      pbarj μ k cls j u v = ∑ p ∈ pairsWith V k j, P2 μ cls p.1 p.2 u v := by
  unfold pbarj
  rcases eq_or_ne ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
    k.choose j : ℝ) 0 with h | h
  · have : pairsWith V k j = ∅ := by
      rw [← card_eq_zero, card_pairsWith]; exact_mod_cast h
    rw [this, sum_empty, h, zero_mul]
  · exact mul_div_cancel₀ _ h

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
        k.choose j : ℝ) * pbarj μ k cls j u v := by
  simp_rw [card_mul_pbarj]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext ⟨K, L⟩
    simp only [mem_product, mem_biUnion, mem_range, mem_filter]
    constructor
    · intro h
      refine ⟨#(K ∩ L), ?_, h, rfl⟩
      have := card_le_card (inter_subset_left : K ∩ L ⊆ K)
      rw [(mem_powersetCard.mp h.1).2] at this; omega
    · rintro ⟨_, _, h, _⟩; exact h
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro p _ hi hj; exact hij (hi ▸ hj)
