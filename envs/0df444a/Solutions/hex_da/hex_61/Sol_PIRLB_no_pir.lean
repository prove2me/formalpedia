-- Prove2me | solution 1 for PIRLB.no_pir
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:06.349523+00:00
-- url     : https://prove2.me/submissions/4048fa60-f927-463b-9c1b-5ea9bfc524ee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_9e.Thm_PIRLB_compress
import Theorems.hex_ac.hex_78.Thm_PIRLB_dual_pir_bound
open Filter Topology

open PIRLB

theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε δ : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε → δ ≤ ε / 3 →
    P.OracleFree → P.ViewBits t → P.SrvQueries q → P.Correct ε → ¬ P.Private δ q := by
  obtain ⟨N₀, hN₀⟩ := dual_pir_bound
  refine ⟨max N₀ 2, ?_⟩
  intro n hn k s t q ε δ P hsk hkn hlog ht hε hδ hfree hview hq hcor hpriv
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  -- s < n
  have hsn : s < n := by
    have h1 : (27 * s : ℝ) ≤ 0.19 * n := by exact_mod_cast (le_trans (by exact_mod_cast hsk) hkn : ((27 * s : ℕ) : ℝ) ≤ 0.19 * n)
    have h2 : (s : ℝ) < n := by
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    exact_mod_cast h2
  obtain ⟨T, hT⟩ := compress (by omega) P t q ε δ hfree hview hq hcor hpriv
  have hub := hN₀ n hn₀ t k (3 * s) ht hlog hkn T
  set x : ℝ := (2 : ℝ) ^ (-(s : ℤ)) with hx
  have hxpos : 0 < x := by positivity
  -- upper bound: success ≤ x
  have hup : T.success ≤ x := by
    refine le_trans hub ?_
    rw [hx, ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (27 * s : ℝ) ≤ k := by exact_mod_cast hsk
    push_cast
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  -- ε ≥ 16 x
  have hε' : 16 * x ≤ ε := by
    have : (2 : ℝ) ^ (4 - (s : ℤ)) = 16 * x := by
      rw [hx, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    linarith
  -- loss ≤ 3 x
  have hloss : (if s = 0 then (2 : ℝ) ^ (2 - (n : ℤ))
        else (2 : ℝ) ^ (1 - (s : ℤ)) + (2 : ℝ) ^ (1 - (n : ℤ))) ≤ 3 * x := by
    split_ifs with hs
    · subst hs
      have : (2 : ℝ) ^ (2 - (n : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      simp only [hx, Nat.cast_zero, neg_zero, zpow_zero] at this ⊢
      linarith
    · have h1 : (2 : ℝ) ^ (1 - (s : ℤ)) = 2 * x := by
        rw [hx, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have h2 : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ x :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
  linarith
