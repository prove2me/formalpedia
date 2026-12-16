-- Prove2me | solution 1 for Sublemma.MO.mo_106862
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:13.243259+00:00
-- url     : https://prove2.me/submissions/9c508cf2-7ae8-4540-9bbe-c3951a318431

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_90.hex_04.Def_Sublemma_Defs_mo_106862

set_option autoImplicit false

open Sublemma.Defs.mo_106862
open Problem

open MeasureTheory

theorem solution : ¬ (∀ (P : List (List (ℤ × ℕ × ℕ))),
      MeasureTheory.volume (semialgSet P) < ⊤ →
      ∀ k : ℕ, 1 ≤ k →
        MeasureTheory.volume (semialgSet P) ≤
          MeasureTheory.volume (truncatedGridCover (semialgSet P) k)) := by
  intro h
  let P : List (List (ℤ × ℕ × ℕ)) :=
    [[(1, 1, 0), (-2, 0, 0)], [(-1, 1, 0), (3, 0, 0)],
     [(1, 0, 1)], [(-1, 0, 1), (1, 0, 0)]]
  have hrect : semialgSet P = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext z
    rw [Set.mem_prod]
    simp [semialgSet, P, evalPoly2, ← sub_eq_add_neg, neg_add_eq_sub, and_assoc]
  have hvol : volume (semialgSet P) = 1 := by
    rw [hrect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num

  have hempty : truncatedGridCover (semialgSet P) 1 = ∅ := by
    simp only [truncatedGridCover, Set.iUnion_eq_empty]
    rintro i hi j _ ⟨z, hz, hc⟩
    rw [hrect] at hz
    have hi' : i < 1 := by simpa using (Finset.mem_Ico.mp hi).2
    have hright : ((i + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (show i + 1 ≤ 1 by omega)
    have hx : z.1 ≤ 1 := by
      exact le_trans (by simpa using hc.1.2) hright
    exact absurd (hz.1.1.trans hx) (by norm_num)
  have hbound := h P (by rw [hvol]; simp) 1 le_rfl
  rw [hvol, hempty, measure_empty] at hbound
  exact one_ne_zero (le_zero_iff.mp hbound)
