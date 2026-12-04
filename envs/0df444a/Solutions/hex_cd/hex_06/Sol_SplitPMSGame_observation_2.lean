-- Prove2me | solution 1 for SplitPMSGame.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:15:50.726955+00:00
-- url     : https://prove2.me/submissions/95242506-65d0-4e31-a186-740174816d35

import Mathlib
import Definitions.hex_7d.hex_ca.Def_SplitPMSGame_IsCoreAlloc
import Definitions.hex_7d.hex_15.Def_SplitPMSGame_unitGame

open SplitPMSGame

namespace SplitPMSGameObs2

/-- Cost of a coalition with `a` 0-players and `b` 1-players. -/
noncomputable def G (a b : ℕ) : ℝ :=
  sptCost (Multiset.replicate a (0 : ℝ) + Multiset.replicate b 1) ((a + b : ℕ) : ℝ)

theorem unitGame_eq (z u : ℕ) (S : Finset (Fin (z + u))) :
    unitGame z u S = G (S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card
      (S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card := by
  have hj : jobsOf (id : Fin (z + u) → Fin (z + u)) S = S := by
    ext k; simp [jobsOf]
  unfold unitGame pmsCost G
  rw [hj]
  congr 1
  · have h1 := Multiset.filter_add_not (fun k : Fin (z + u) => (k : ℕ) < z) S.val
    rw [← h1, Multiset.map_add]
    congr 1
    · rw [Multiset.eq_replicate]
      refine ⟨by simp; rfl, ?_⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
      have := (Multiset.mem_filter.1 hk).2
      simp [this]
    · rw [Multiset.eq_replicate]
      refine ⟨by simp; rfl, ?_⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
      have := (Multiset.mem_filter.1 hk).2
      simp [this]
  · unfold speed
    simp only [Rat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun k : Fin (z + u) => (k : ℕ) < z)]

theorem card_lt (z u : ℕ) :
    (Finset.univ.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card = z := by
  rw [Finset.card_filter, Fin.sum_univ_add]
  simp

theorem card_not_lt (z u : ℕ) :
    (Finset.univ.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card = u := by
  rw [Finset.card_filter, Fin.sum_univ_add]
  simp

theorem cUnit_eq (z u : ℕ) : cUnit z u = G z u := by
  rw [cUnit, unitGame_eq, card_lt, card_not_lt]

theorem sum_symAlloc (z u : ℕ) (α β : ℝ) :
    ∑ k, symAlloc z u α β k = z * α + u * β := by
  rw [Fin.sum_univ_add]
  simp [symAlloc]

end SplitPMSGameObs2

open SplitPMSGameObs2 in
theorem solution (z u : ℕ) (hz : 1 ≤ z) (hu : 1 ≤ u) (α β : ℝ)
    (h : SplitPMSGame.IsCoreAlloc (SplitPMSGame.unitGame z u) Finset.univ
      (SplitPMSGame.symAlloc z u α β)) :
    -α ≤ -(SplitPMSGame.cUnit z u - SplitPMSGame.cUnit (z - 1) u) ∧
      β ≥ SplitPMSGame.cUnit z u - SplitPMSGame.cUnit z (u - 1) := by
  obtain ⟨heff, hrat⟩ := h
  rw [sum_symAlloc] at heff
  have hc : SplitPMSGame.cUnit z u = SplitPMSGame.unitGame z u Finset.univ := rfl
  constructor
  · set i0 : Fin (z + u) := ⟨0, by omega⟩
    have h1 := hrat (Finset.univ.erase i0) (Finset.erase_subset _ _)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_symAlloc] at h1
    have hx : SplitPMSGame.symAlloc z u α β i0 = α := by
      simp [SplitPMSGame.symAlloc, i0]; omega
    rw [hx, unitGame_eq, Finset.filter_erase, Finset.filter_erase,
      Finset.card_erase_of_mem (by simp [i0]; omega),
      Finset.erase_eq_of_notMem (by simp [i0]; omega), card_lt, card_not_lt,
      ← cUnit_eq] at h1
    linarith
  · set i0 : Fin (z + u) := ⟨z, by omega⟩
    have h1 := hrat (Finset.univ.erase i0) (Finset.erase_subset _ _)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_symAlloc] at h1
    have hx : SplitPMSGame.symAlloc z u α β i0 = β := by
      simp [SplitPMSGame.symAlloc, i0]
    rw [hx, unitGame_eq, Finset.filter_erase, Finset.filter_erase,
      Finset.erase_eq_of_notMem (by simp [i0]),
      Finset.card_erase_of_mem (by simp [i0]), card_lt, card_not_lt,
      ← cUnit_eq] at h1
    linarith
