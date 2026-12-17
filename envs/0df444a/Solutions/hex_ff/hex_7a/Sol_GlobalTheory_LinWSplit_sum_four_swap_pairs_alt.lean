-- Prove2me | solution 1 for GlobalTheory.LinWSplit.sum_four_swap_pairs_alt
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:45.474078+00:00
-- url     : https://prove2.me/submissions/52f71f52-d9f6-400b-aae3-553316f1fbb8

import Mathlib

open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open ValuativeRel
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution {R α β : Type} [AddCommMonoid R] [Fintype α] [Fintype β] (f : α → β → α → β → R) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := by
          apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
          apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm

