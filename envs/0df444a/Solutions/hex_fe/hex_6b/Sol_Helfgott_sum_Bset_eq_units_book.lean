-- Prove2me | solution 1 for Helfgott.sum_Bset_eq_units_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T08:21:18.790128+00:00
-- url     : https://prove2.me/submissions/57c5cd43-ba58-440e-95c5-7f24b97d064d

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs

open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

lemma sum_zmod_eq_sum_range_book {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (F : ZMod N → M) : ∑ x : ZMod N, F x = ∑ c ∈ Finset.range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

end Helfgott

open Helfgott MeasureTheory Set Finset

theorem solution {q : ℕ} [NeZero q] (F : ℝ → ℝ) (β : ℝ) :
    ∑ b ∈ Bset q, F ((b : ℝ) / (q : ℝ) + β) =
      ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, F ((b.val : ℝ) / (q : ℝ) + β) := by
  classical
  rw [Finset.sum_filter, sum_zmod_eq_sum_range_book, Bset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcq := Finset.mem_range.1 hc
  rw [ZMod.val_cast_of_lt hcq]
  congr 1
  exact propext (ZMod.isUnit_iff_coprime c q).symm
