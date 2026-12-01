-- Prove2me | solution 1 for PIRLB.main
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:08.917899+00:00
-- url     : https://prove2.me/submissions/c7ccdfca-1600-44c6-9a06-730bdf8092ec
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_61.Thm_PIRLB_no_pir
open Filter Topology

open PIRLB

theorem solution (n k s t q : ℕ → ℕ) (ε δ : ℕ → ℝ) (P : ∀ l, Scheme (n l) (k l) (s l))
    (ht : Tendsto (fun l => (t l : ℝ) / n l) atTop (𝓝 0))
    (hs : Tendsto (fun l => (s l : ℝ) / Real.logb 2 (n l + l)) atTop atTop)
    (hk : ∀ᶠ l in atTop, 27 * s l ≤ k l ∧ (k l : ℝ) ≤ 0.19 * n l)
    (hε : ∀ᶠ l in atTop, (2 : ℝ) ^ (4 - (s l : ℤ)) ≤ ε l)
    (hδ : ∀ᶠ l in atTop, δ l ≤ ε l / 3)
    (hfree : ∀ᶠ l in atTop, (P l).OracleFree)
    (hview : ∀ᶠ l in atTop, (P l).ViewBits (t l))
    (hq : ∀ᶠ l in atTop, (P l).SrvQueries (q l))
    (hcor : ∀ᶠ l in atTop, (P l).Correct (ε l)) :
    ¬ ∀ᶠ l in atTop, (P l).Private (δ l) (q l) := by
  obtain ⟨N, hN⟩ := no_pir
  intro hpriv
  set M : ℝ := max (N : ℝ) (1000 / 27) with hM
  have hsM : ∀ᶠ l in atTop, M ≤ (s l : ℝ) / Real.logb 2 (n l + l) :=
    hs.eventually (eventually_ge_atTop M)
  have hl2 : ∀ᶠ l : ℕ in atTop, 2 ≤ l := eventually_ge_atTop 2
  have ht' : ∀ᶠ l in atTop, (t l : ℝ) / n l < 1 / 2 :=
    ht (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hfalse : ∀ᶠ l : ℕ in atTop, False := by
    filter_upwards [hsM, hl2, ht', hk, hε, hδ, hfree, hview, hq, hcor, hpriv] with
      l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    obtain ⟨hsk, hkn⟩ := h4
    set L : ℝ := Real.logb 2 (n l + l) with hL
    have hnl : (2 : ℝ) ≤ (n l : ℝ) + l := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast h2
      linarith [(Nat.cast_nonneg (n l) : (0 : ℝ) ≤ n l)]
    have hL1 : 1 ≤ L := by
      rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using hnl
    have hMN : (N : ℝ) ≤ M := le_max_left _ _
    have hM27 : (1000 / 27 : ℝ) ≤ M := le_max_right _ _
    have hML : M * L ≤ s l := (le_div_iff₀ (by linarith)).1 h1
    have hsk' : (27 * s l : ℝ) ≤ k l := by exact_mod_cast hsk
    have hs0 : (0 : ℝ) ≤ s l := Nat.cast_nonneg _
    have hsn : (s l : ℝ) ≤ n l := by linarith
    have hMLge : M ≤ M * L := by nlinarith
    have hNn : N ≤ n l := by
      have : (N : ℝ) ≤ n l := by linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n l := by linarith
    have hlogn : Real.logb 2 (n l) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) hnpos (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
    have hlog : 1000 * Real.logb 2 (n l) ≤ k l := by nlinarith
    have h2t : 2 * t l ≤ n l := by
      have : (t l : ℝ) < n l / 2 := by
        rw [div_lt_iff₀ hnpos] at h3; linarith
      have : (2 * t l : ℝ) ≤ n l := by linarith
      exact_mod_cast this
    exact hN (n l) hNn (k l) (s l) (t l) (q l) (ε l) (δ l) (P l) hsk hkn hlog h2t h5 h6
      h7 h8 h9 h10 h11
  obtain ⟨_, h⟩ := hfalse.exists
  exact h
