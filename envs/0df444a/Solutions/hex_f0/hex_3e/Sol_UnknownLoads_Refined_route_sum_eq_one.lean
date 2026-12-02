-- Prove2me | solution 1 for UnknownLoads.Refined.route_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:35:27.716266+00:00
-- url     : https://prove2.me/submissions/4b23f59a-fb7a-4839-93d8-c6a668f6e31a

import Mathlib
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction

open MeasureTheory Set Filter Topology

namespace UnknownLoads.Refined.RouteAux

open UnknownLoads.Refined

lemma tele (y : ℕ → ℝ) (hy : Monotone y) (u : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (if u ∈ Ico (y (i - 1)) (y i) then (1 : ℝ) else 0) =
      (if u < y M then 1 else 0) - (if u < y 0 then 1 else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel, mem_Ico]
    have h := hy (Nat.le_succ M)
    by_cases h1 : u < y M
    · have h2 : u < y (M + 1) := lt_of_lt_of_le h1 h
      simp [h1, h2, not_le.mpr h1]
    · by_cases h2 : u < y (M + 1)
      · simp [h1, h2, not_lt.mp h1]; ring
      · simp [h1, h2]

lemma occ_anti {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) : Antitone q :=
  antitone_nat_of_succ_le hq.2.2

lemma occ_eq_one {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (hb : q b = 1) :
    q a = 1 :=
  le_antisymm (hq.2.1 a).2 (hb ▸ occ_anti hq hab)

lemma occ_eq_zero {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (ha : q a = 0) :
    q b = 0 :=
  le_antisymm (ha ▸ occ_anti hq hab) (hq.2.1 b).1

end UnknownLoads.Refined.RouteAux

open UnknownLoads.Refined UnknownLoads.Refined.RouteAux

theorem solution (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ K M : ℕ) (hK : q K = 0) (hKM : K ≤ M) (hℓM : ℓ + Δ ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i = 1 := by
  have hq0 : q 0 = 1 := hq.1
  have hℓh : ℓ ≤ ℓ + Δ := Nat.le_add_right ℓ Δ
  -- reduce to a telescoping sum for a suitable monotone `y`
  suffices H : ∃ y : ℕ → ℝ, Monotone y ∧ y 0 = 0 ∧ y M = 1 ∧
      ∀ i ∈ Finset.Icc 1 M, route Δ u q ℓ i = if u ∈ Ico (y (i - 1)) (y i) then 1 else 0 by
    obtain ⟨y, hy, hy0, hyM, hr⟩ := H
    rw [Finset.sum_congr rfl hr, tele y hy u M, hy0, hyM]
    simp [hu.2, not_lt.mpr hu.1]
  by_cases hA : q ℓ < 1
  · -- Case A: some pool has fewer than `ℓ` tasks
    have hd : 0 < 1 - q ℓ := by linarith
    refine ⟨fun i => (1 - q (min i ℓ)) / (1 - q ℓ), ?_, ?_, ?_, ?_⟩
    · intro a b hab
      apply div_le_div_of_nonneg_right _ hd.le
      have := occ_anti hq (min_le_min_right ℓ hab)
      linarith
    · simp [hq0]
    · simp only [min_eq_right (hℓh.trans hℓM)]; exact div_self hd.ne'
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hqh : ¬ q (ℓ + Δ) = 1 := fun e => by
        have := occ_eq_one hq hℓh e; linarith
      unfold route intJ
      by_cases c1 : i - 1 < ℓ
      · have e1 : min (i - 1) ℓ = i - 1 := min_eq_left c1.le
        have e2 : min i ℓ = i := min_eq_left (by omega)
        simp [c1, hA, e1, e2]
      · have e1 : min (i - 1) ℓ = ℓ := min_eq_right (by omega)
        have e2 : min i ℓ = ℓ := min_eq_right (by omega)
        simp [c1, hA.ne, hqh, e1, e2]
  · have hℓ1 : q ℓ = 1 := le_antisymm (hq.2.1 ℓ).2 (not_lt.mp hA)
    by_cases hB : q (ℓ + Δ) < 1
    · -- Case B: all pools have at least `ℓ` tasks, some fewer than `(ℓ + Δ)`
      have hd : 0 < 1 - q (ℓ + Δ) := by linarith
      refine ⟨fun i => (1 - q (min i (ℓ + Δ))) / (1 - q (ℓ + Δ)), ?_, ?_, ?_, ?_⟩
      · intro a b hab
        apply div_le_div_of_nonneg_right _ hd.le
        have := occ_anti hq (min_le_min_right (ℓ + Δ) hab)
        linarith
      · simp [hq0]
      · simp only [min_eq_right hℓM]; exact div_self hd.ne'
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ
        by_cases c1 : i - 1 < ℓ
        · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
          have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
          have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, e1, e2, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
            have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
            simp [c1, c2, hℓ1, hB, e1, e2]
          · have e1 : min (i - 1) (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            have e2 : min i (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            simp [c1, c2, hB.ne, e1, e2]
    · -- Case C: all pools have at least `(ℓ + Δ)` tasks
      have hh1 : q (ℓ + Δ) = 1 := le_antisymm (hq.2.1 (ℓ + Δ)).2 (not_lt.mp hB)
      refine ⟨fun i => 1 - q i, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        have := occ_anti hq hab
        simp only; linarith
      · simp [hq0]
      · simp [occ_eq_zero hq hKM hK]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ intI
        by_cases c1 : i - 1 < ℓ
        · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hh1
            have q2 : q i = 1 := occ_eq_one hq (by omega) hh1
            simp [c1, c2, hℓ1, hB, q1, q2]
          · simp [c1, c2, hh1]
