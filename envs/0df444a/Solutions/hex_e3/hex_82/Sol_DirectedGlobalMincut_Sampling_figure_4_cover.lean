-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.figure_4_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:18:30.460143+00:00
-- url     : https://prove2.me/submissions/c18cecb6-5954-402c-bb4c-2d154e9f5300

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

open Classical
open DirectedGlobalMincut.Sampling

namespace Fig4

lemma seg : segmentIntervals [1, 2, 3, 4] =
    [(0, 4, 0), (0, 2, 1), (0, 1, 2), (1, 2, 2), (2, 4, 1), (2, 3, 2), (3, 4, 2)] := by
  unfold segmentIntervals
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons, List.length_nil]
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num
  rw [MenuPricing.segTree]; norm_num

lemma cover : intervalCover [1, 2, 3, 4] ({1, 2, 3} : Finset ℕ) = {(0, 2, 1), (2, 3, 2)} := by
  unfold intervalCover
  rw [seg]
  ext p
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; revert h1; decide
    · left; rfl
    · exfalso; exact h2 (0, 2, 1) (by simp) ⟨rfl, by norm_num, by norm_num⟩ (by decide)
    · exfalso; exact h2 (0, 2, 1) (by simp) ⟨rfl, by norm_num, by norm_num⟩ (by decide)
    · exfalso; revert h1; decide
    · right; rfl
    · exfalso; revert h1; decide
  · rintro (rfl | rfl)
    · refine ⟨by simp, by decide, ?_⟩
      intro q hq hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨hd, _, _⟩ := hch
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> decide
    · refine ⟨by simp, by decide, ?_⟩
      intro q hq hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨hd, h1, h2⟩ := hch
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> decide

end Fig4

theorem solution :
    segmentIntervals [1, 2, 3, 4] =
      [(0, 4, 0), (0, 2, 1), (0, 1, 2), (1, 2, 2), (2, 4, 1), (2, 3, 2), (3, 4, 2)] ∧
    intervalEdges [1, 2, 3, 4] (0, 2, 1) = [1, 2] ∧ intervalEdges [1, 2, 3, 4] (2, 3, 2) = [3] ∧
    intervalCover [1, 2, 3, 4] ({1, 2, 3} : Finset ℕ) = {(0, 2, 1), (2, 3, 2)} :=
  ⟨Fig4.seg, rfl, rfl, Fig4.cover⟩
