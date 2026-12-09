-- Prove2me | solution 1 for Chemla2026.floor_gain_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:39:50.38324+00:00
-- url     : https://prove2.me/submissions/db141bf4-966e-48ed-8c8e-6cb7e55cabc7

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs

open Chemla2026

theorem fg_le_top {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (k : Fin N) : (b k : ℕ) ≤ topIdx b :=
  Finset.le_sup (f := fun i => (b i : ℕ)) (Finset.mem_univ k)

theorem fg_wp_nonneg {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (k : Fin N) : 0 ≤ winProb b k := by
  unfold winProb; split_ifs <;> positivity

theorem fg_wp_zero {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (k : Fin N)
    (h : (b k : ℕ) ≠ topIdx b) : winProb b k = 0 := by
  unfold winProb; simp [h]

theorem fg_wp_le_one {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (k : Fin N) : winProb b k ≤ 1 := by
  unfold winProb
  split_ifs with h
  · have : 1 ≤ (Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card :=
      Finset.card_pos.mpr ⟨k, by simp [h]⟩
    have : (1 : ℝ) ≤ ((Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card : ℝ) := by
      exact_mod_cast this
    rw [div_le_one (by linarith)]; exact this
  · norm_num

theorem fg_wp_pair {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i j : Fin N) (hij : i ≠ j) :
    winProb b i + winProb b j ≤ 1 := by
  by_cases hi : (b i : ℕ) = topIdx b
  · by_cases hj : (b j : ℕ) = topIdx b
    · unfold winProb
      simp only [hi, hj, if_true]
      have h2 : 2 ≤ (Finset.univ.filter fun k => (b k : ℕ) = topIdx b).card := by
        have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ.filter fun k => (b k : ℕ) = topIdx b := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hi, hj]
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hij] at this
      have : (2 : ℝ) ≤ ((Finset.univ.filter fun k => (b k : ℕ) = topIdx b).card : ℝ) := by
        exact_mod_cast h2
      rw [← add_div, div_le_one (by linarith)]; linarith
    · rw [fg_wp_zero b j hj, add_zero]; exact fg_wp_le_one b i
  · rw [fg_wp_zero b i hi, zero_add]; exact fg_wp_le_one b j

theorem fg_dev {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (b : Profile c) (i : Fin N) (r : ℕ)
    (hr : r ≤ c i) (hrt : topIdx b < r) :
    payoff η (Function.update b i (floorMap (c i) r (b i))) i = ((c i : ℝ) - r) * η := by
  set b' := Function.update b i (floorMap (c i) r (b i)) with hb'
  have hbi : (b' i : ℕ) = r := by
    rw [hb', Function.update_self]
    simp only [floorMap]
    have := fg_le_top b i
    rw [min_eq_left hr]; omega
  have hother : ∀ k, k ≠ i → (b' k : ℕ) < r := by
    intro k hk
    rw [hb', Function.update_of_ne hk]
    have := fg_le_top b k; omega
  have htop : topIdx b' = r := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      by_cases hk : k = i
      · subst hk; rw [hbi]
      · exact (hother k hk).le
    · rw [← hbi]; exact fg_le_top b' i
  have hfilt : (Finset.univ.filter fun k => (b' k : ℕ) = topIdx b') = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, htop]
    constructor
    · intro hk; by_contra hne; have := hother k hne; omega
    · rintro rfl; exact hbi
  unfold payoff winProb
  rw [hfilt, hbi, htop]
  simp

theorem solution {N : ℕ} {c : Fin N → ℕ} [NeZero N] (η : ℝ) (hη : 0 ≤ η) (b : Profile c)
    (i j : Fin N) (hij : i ≠ j) (m r : ℕ) (hmi : m ≤ c i) (hmj : m ≤ c j) (hrm : r ≤ m)
    (hrt : topIdx b < r) :
    (2 * ((m : ℝ) - r) - ((m : ℝ) - topIdx b)) * η ≤
      (payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i) +
      (payoff η (Function.update b j (floorMap (c j) r (b j))) j - payoff η b j) := by
  rw [fg_dev η b i r (by omega) hrt, fg_dev η b j r (by omega) hrt]
  set t := topIdx b with ht
  -- rewrite original payoffs with the top index
  have hpay : ∀ k, payoff η b k = ((c k : ℝ) - t) * η * winProb b k := by
    intro k
    unfold payoff
    by_cases hk : (b k : ℕ) = t
    · rw [hk]
    · rw [fg_wp_zero b k hk]; ring
  rw [hpay i, hpay j]
  have hti : (t : ℝ) ≤ c i := by exact_mod_cast (by omega : t ≤ c i)
  have htj : (t : ℝ) ≤ c j := by exact_mod_cast (by omega : t ≤ c j)
  have hmi' : (m : ℝ) ≤ c i := by exact_mod_cast hmi
  have hmj' : (m : ℝ) ≤ c j := by exact_mod_cast hmj
  have hrm' : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have hrt' : (t : ℝ) ≤ r := by exact_mod_cast hrt.le
  have hwi := fg_wp_nonneg b i
  have hwj := fg_wp_nonneg b j
  have hsum := fg_wp_pair b i j hij
  set wi := winProb b i
  set wj := winProb b j
  -- (c_i - t) wi + (c_j - t) wj ≤ max(c_i,c_j) - t ≤ c_i + c_j - m - t
  have key : ((c i : ℝ) - t) * wi + ((c j : ℝ) - t) * wj ≤ (c i : ℝ) + c j - m - t := by
    rcases le_total (c i : ℝ) (c j) with h | h
    · nlinarith
    · nlinarith
  nlinarith
