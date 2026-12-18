-- Prove2me | solution 1 for SparseWinLose.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:59:08.75359+00:00
-- url     : https://prove2.me/submissions/702e9613-27c5-4a5a-93d7-17500f382a80

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

namespace SparseWinLose.L11

lemma cnt_one {N : ℕ} (v : Fin N → ℝ) (x : Fin N) (h : ∀ c, v c = 1 ↔ c = x) :
    cnt v {1} = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
    Finset.mem_singleton]
  convert h c

end SparseWinLose.L11

open SparseWinLose SparseWinLose.L11 in
theorem solution (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : k ≤ m) :
    ExtendsBy (· = 1) B (TypeTwo.simB k B) := by
  classical
  let ρ : Fin n → Fin (3 * k + n) := fun i => ⟨3 * k + i.val, by omega⟩
  let γ : Fin m → Fin (4 * k + (m - k)) := fun j =>
    if h : j.val < k then ⟨4 * j.val + 3, by omega⟩ else ⟨4 * k + (j.val - k), by omega⟩
  refine ⟨ρ, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; simp only [ρ, Fin.mk_lt_mk]; exact Nat.add_lt_add_left hab _
  · intro a b hab
    have hab' : a.val < b.val := hab
    simp only [γ]
    split_ifs with h1 h2 h2 <;> simp only [Fin.mk_lt_mk] <;> omega
  · intro i j
    simp only [TypeTwo.simB, ρ, γ]
    by_cases hj : j.val < k
    · simp only [hj, dif_pos]
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [getE]
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
    · simp only [hj, dif_neg, not_false_eq_true]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [getE]
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
  · intro r hr
    have hr' : r.val < 3 * k := by
      by_contra h
      exact hr ⟨⟨r.val - 3 * k, by omega⟩, Fin.ext (by simp [ρ]; omega)⟩
    have hv : ∀ c, TypeTwo.simB k B r c = 0 ∨ TypeTwo.simB k B r c = 1 := by
      intro c
      simp only [TypeTwo.simB, TypeTwo.T, if_pos hr']
      split_ifs <;> simp
    refine ⟨hv, cnt_one _ ⟨4 * (r.val / 3) + (r.val % 3 + 1) % 3, by omega⟩ ?_⟩
    intro c
    simp only [TypeTwo.simB, TypeTwo.T, if_pos hr', Fin.ext_iff]
    constructor
    · intro h
      split_ifs at h with h1 h2 <;> norm_num at h
      omega
    · intro h
      rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)]
  · intro c hc
    have hc' : c.val < 4 * k ∧ c.val % 4 ≠ 3 := by
      by_contra h
      rcases not_and_or.mp h with h | h
      · exact hc ⟨⟨k + (c.val - 4 * k), by omega⟩, Fin.ext (by
          simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
      · push Not at h
        by_cases h3 : c.val < 4 * k
        · exact hc ⟨⟨c.val / 4, by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_pos (show c.val / 4 < k by omega)]; simp; omega)⟩
        · exact hc ⟨⟨k + (c.val - 4 * k), by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
    have hv : ∀ r, TypeTwo.simB k B r c = 0 ∨ TypeTwo.simB k B r c = 1 := by
      intro r
      simp only [TypeTwo.simB, TypeTwo.T]
      split_ifs <;> simp_all
    refine ⟨hv, cnt_one _ ⟨3 * (c.val / 4) + (c.val % 4 + 2) % 3, by omega⟩ ?_⟩
    intro r
    simp only [TypeTwo.simB, TypeTwo.T, Fin.ext_iff]
    constructor
    · intro h
      split_ifs at h with h1 h2 h3 <;> norm_num at h
      all_goals omega
    · intro h
      rw [if_pos (by omega), if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)]
