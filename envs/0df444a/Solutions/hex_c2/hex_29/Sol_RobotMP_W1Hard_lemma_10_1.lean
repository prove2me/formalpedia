-- Prove2me | solution 1 for RobotMP.W1Hard.lemma_10_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:28:34.89797+00:00
-- url     : https://prove2.me/submissions/0c014145-6b01-4db9-8e3b-103089217ab4

import Mathlib
import Definitions.hex_d8.hex_47.Def_UnitSquarePack_NPHard_Squares
import Definitions.hex_2a.hex_9d.Def_RobotMP_W1Hard_ReferenceCenters


open MeasureTheory Set

lemma robotmp_one_dim (a : ℝ) :
    volume (Icc a (a + 2) ∩ ⋃ k : ℤ, Icc (2 * (k : ℝ)) (2 * k + 1)) = 1 := by
  set k := ⌊a / 2⌋ with hk
  have h1 : (k : ℝ) ≤ a / 2 := Int.floor_le _
  have h2 : a / 2 < k + 1 := Int.lt_floor_add_one _
  have key : ∀ x ∈ Icc a (a + 2), ∀ j : ℤ, x ∈ Icc (2 * (j : ℝ)) (2 * j + 1) →
      j = k ∨ j = k + 1 := by
    rintro x ⟨hx1, hx2⟩ j ⟨hj1, hj2⟩
    have h3 : (j : ℝ) < k + 2 := by linarith
    have h4 : (k : ℝ) - 1 < j := by linarith
    have h5 : j < k + 2 := by exact_mod_cast h3
    have h6 : k - 1 < j := by exact_mod_cast h4
    omega
  rcases le_or_gt a (2 * k + 1) with ha | ha
  · have hset : Icc a (a + 2) ∩ ⋃ k : ℤ, Icc (2 * (k : ℝ)) (2 * k + 1) =
        Icc a (2 * k + 1) ∪ Icc (2 * (k : ℝ) + 2) (a + 2) := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_union]
      constructor
      · rintro ⟨hx, j, hj⟩
        rcases key x hx j hj with rfl | rfl
        · exact Or.inl ⟨hx.1, hj.2⟩
        · push_cast at hj
          exact Or.inr ⟨by linarith [hj.1], hx.2⟩
      · rintro (h | h)
        · exact ⟨⟨h.1, by linarith [h.2]⟩, k, by linarith [h.1], h.2⟩
        · refine ⟨⟨by linarith [h.1], h.2⟩, k + 1, ?_, ?_⟩ <;> push_cast <;> linarith [h.1, h.2]
    rw [hset, measure_union _ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    · rw [← ENNReal.ofReal_one]; congr 1; ring
    · rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨hy, _⟩
      linarith
  · have hset : Icc a (a + 2) ∩ ⋃ k : ℤ, Icc (2 * (k : ℝ)) (2 * k + 1) =
        Icc (2 * (k : ℝ) + 2) (2 * k + 3) := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hx, j, hj⟩
        rcases key x hx j hj with rfl | rfl
        · exact absurd (lt_of_lt_of_le ha hx.1) (not_lt.mpr hj.2)
        · push_cast at hj
          exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · rintro h
        refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, k + 1, ?_, ?_⟩ <;> push_cast <;>
          linarith [h.1, h.2]
    rw [hset, Real.volume_Icc, ← ENNReal.ofReal_one]
    congr 1; ring

theorem solution (c : ℝ × ℝ) :
    MeasureTheory.volume (UnitSquarePack.NPHard.square2 c ∩ RobotMP.W1Hard.refCenters) = 1 := by
  have hE : RobotMP.W1Hard.refCenters =
      (⋃ k : ℤ, Icc (2 * (k : ℝ)) (2 * k + 1)) ×ˢ ⋃ k : ℤ, Icc (2 * (k : ℝ)) (2 * k + 1) := by
    ext x
    simp only [RobotMP.W1Hard.refCenters, RobotMP.W1Hard.refCenter, mem_iUnion, mem_prod,
      Prod.exists]
    constructor
    · rintro ⟨a, b, h1, h2⟩
      exact ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
    · rintro ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
      exact ⟨a, b, h1, h2⟩
  rw [hE, UnitSquarePack.NPHard.square2, prod_inter_prod, Measure.volume_eq_prod,
    Measure.prod_prod, robotmp_one_dim, robotmp_one_dim, one_mul]
