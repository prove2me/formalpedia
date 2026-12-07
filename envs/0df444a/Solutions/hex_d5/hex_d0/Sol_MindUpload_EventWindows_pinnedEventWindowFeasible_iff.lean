-- Prove2me | solution 1 for MindUpload.EventWindows.pinnedEventWindowFeasible_iff
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:56:13.482488+00:00
-- url     : https://prove2.me/submissions/fd872808-cc80-4699-8d61-ba831b26ad5b

import Mathlib
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Monotone.Basic

theorem solution
    (n k : ℕ) (hk : k < n) (l u : ℕ → ℤ)
    (d : ℤ) (_hd : 0 ≤ d) (v : ℤ) :
    let L : ℕ → ℤ := fun i => l i - (i : ℤ)*d
    let U : ℕ → ℤ := fun j => u j - (j : ℤ)*d
    let w := v - (k : ℤ)*d
    (∃ t : ℕ → ℤ, Monotone (fun i => t i - (i : ℤ)*d) ∧
      (∀ i < n, l i ≤ t i ∧ t i ≤ u i) ∧ t k = v) ↔
      (∀ i j, i ≤ j → j < n → L i ≤ U j) ∧
      (∀ i ≤ k, L i ≤ w) ∧
      (∀ j, k ≤ j → j < n → w ≤ U j) := by
  dsimp only
  constructor
  · rintro ⟨t, htmono, htbound, htk⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hjn
      have hi : l i ≤ t i := (htbound i (lt_of_le_of_lt hij hjn)).1
      have hj : t j ≤ u j := (htbound j hjn).2
      have hm : t i - (i : ℤ)*d ≤ t j - (j : ℤ)*d := htmono hij
      linarith
    · intro i hik
      have hi : l i ≤ t i := (htbound i (lt_of_le_of_lt hik hk)).1
      have hm : t i - (i : ℤ)*d ≤ t k - (k : ℤ)*d := htmono hik
      linarith
    · intro j hkj hjn
      have hj : t j ≤ u j := (htbound j hjn).2
      have hm : t k - (k : ℤ)*d ≤ t j - (j : ℤ)*d := htmono hkj
      linarith
  · rintro ⟨h1, h2, h3⟩
    let L : ℕ → ℤ := fun i => l i - (i : ℤ)*d
    let U : ℕ → ℤ := fun j => u j - (j : ℤ)*d
    let w : ℤ := v - (k : ℤ)*d
    have h1' : ∀ i j, i ≤ j → j < n → L i ≤ U j := h1
    have h2' : ∀ i ≤ k, L i ≤ w := h2
    have h3' : ∀ j, k ≤ j → j < n → w ≤ U j := h3
    have hne : ∀ i : ℕ, (Finset.range (i + 1)).Nonempty :=
      fun i => ⟨0, Finset.mem_range.mpr (Nat.succ_pos i)⟩
    let A : ℕ → ℤ := fun i => (Finset.range (i + 1)).sup' (hne i) L
    have hA_def : ∀ i, A i = (Finset.range (i + 1)).sup' (hne i) L := fun i => rfl
    let s : ℕ → ℤ := fun i => if i < k then A i else max w (A i)
    have hs_def : ∀ i, s i = (if i < k then A i else max w (A i)) := fun i => rfl
    let t : ℕ → ℤ := fun i => s i + (i : ℤ)*d
    -- Pointwise lower bound for the prefix sup.
    have hL_le_A : ∀ i, L i ≤ A i := by
      intro i
      rw [hA_def i]
      exact Finset.le_sup' (f := L) (Finset.mem_range.mpr (Nat.lt_succ_self i))
    -- Prefix sup is bounded above by U i.
    have hA_le_U : ∀ i, i < n → A i ≤ U i := by
      intro i hi
      rw [hA_def i]
      refine Finset.sup'_le (hne i) L ?_
      intro x hx
      rw [Finset.mem_range] at hx
      exact h1' x i (by omega) hi
    -- Prefix sup up to k is bounded above by w.
    have hA_le_w : A k ≤ w := by
      rw [hA_def k]
      refine Finset.sup'_le (hne k) L ?_
      intro x hx
      rw [Finset.mem_range] at hx
      exact h2' x (by omega)
    -- The prefix sup is monotone.
    have hmonoA : Monotone A := by
      apply monotone_nat_of_le_succ
      intro i
      rw [hA_def i, hA_def (i + 1)]
      refine Finset.sup'_le (hne i) L ?_
      intro x hx
      rw [Finset.mem_range] at hx
      exact Finset.le_sup' (f := L)
        (Finset.mem_range.mpr (by omega : x < i + 1 + 1))
    -- The constructed function is monotone.
    have hmonoS : Monotone s := by
      apply monotone_nat_of_le_succ
      intro i
      rw [hs_def i, hs_def (i + 1)]
      by_cases hik : i < k
      · rw [if_pos hik]
        by_cases hi1 : i + 1 < k
        · rw [if_pos hi1]
          exact hmonoA (Nat.le_succ i)
        · rw [if_neg hi1]
          exact le_trans (hmonoA (Nat.le_succ i)) (le_max_right w (A (i + 1)))
      · rw [if_neg hik]
        by_cases hi1 : i + 1 < k
        · exact absurd (lt_of_le_of_lt (Nat.le_succ i) hi1) hik
        · rw [if_neg hi1]
          exact max_le_max le_rfl (hmonoA (Nat.le_succ i))
    -- Value at k.
    have hsk : s k = w := by
      rw [hs_def k, if_neg (lt_irrefl k)]
      exact le_antisymm (max_le le_rfl hA_le_w) (le_max_left w (A k))
    -- The window bounds in shifted coordinates.
    have hbound : ∀ i < n, L i ≤ s i ∧ s i ≤ U i := by
      intro i hi
      by_cases hik : i < k
      · rw [hs_def i, if_pos hik]
        exact ⟨hL_le_A i, hA_le_U i hi⟩
      · have hki : k ≤ i := by omega
        rw [hs_def i, if_neg hik]
        exact ⟨le_trans (hL_le_A i) (le_max_right w (A i)),
          max_le (h3' i hki hi) (hA_le_U i hi)⟩
    -- Transfer back to t = s + i*d.
    have ht_bound : ∀ i < n, l i ≤ t i ∧ t i ≤ u i := by
      intro i hi
      have hb := hbound i hi
      have hb1 : l i - (i : ℤ)*d ≤ s i := hb.1
      have hb2 : s i ≤ u i - (i : ℤ)*d := hb.2
      constructor
      · show l i ≤ s i + (i : ℤ)*d
        linarith
      · show s i + (i : ℤ)*d ≤ u i
        linarith
    have ht_k : t k = v := by
      show s k + (k : ℤ)*d = v
      rw [hsk]
      show v - (k : ℤ)*d + (k : ℤ)*d = v
      ring
    have ht_mono : Monotone (fun i => t i - (i : ℤ)*d) := by
      have hfun : (fun i => t i - (i : ℤ)*d) = s := by
        funext i
        show s i + (i : ℤ)*d - (i : ℤ)*d = s i
        ring
      rw [hfun]
      exact hmonoS
    exact ⟨t, ht_mono, ht_bound, ht_k⟩
