-- Prove2me | solution 1 for NoLowDegTest.corollary_3_18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:17:21.415401+00:00
-- url     : https://prove2.me/submissions/b1163d41-52d5-477f-a7b9-1a0679945994
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Theorems.hex_a1.hex_fa.Thm_NoLowDegTest_theorem_3_17

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

open NoLowDegTest

/-- Corollary 3.18, arXiv:2608.00265v1, p. 18: in the setting of Theorem 3.17 (fixed prime `q`,
degrees `d(m) ≥ 1`, `M(m) = binom(⌊m/2⌋, ⌊(d(m)−1)/2⌋)`), suppose `M = 2^{o(m)}`. Then for any
`a < ¼ log₂ q`, the uniform ensemble of degree-`d` phase states is a `2^{−am}`-approximate state
`t`-design for `t = Ω(M)`: there is `c > 0` such that, for all large `m`, every `t ≤ c·M(m)` works. -/
theorem solution (q : ℕ) [Fact q.Prime] (d : ℕ → ℕ) (hd : ∀ m, 1 ≤ d m)
    (hM : ∀ κ : ℝ, 0 < κ → ∀ᶠ m : ℕ in Filter.atTop, (((m / 2).choose ((d m - 1) / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (κ * m)) :
    ∀ a : ℝ, a < Real.logb 2 q / 4 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ t : ℕ,
      (t : ℝ) ≤ c * (((m / 2).choose ((d m - 1) / 2) : ℕ) : ℝ) →
      traceNorm (rho (RM q m (d m)) t - rhoHaar (Fin m → ZMod q) t) / 2 ≤ (2 : ℝ) ^ (-(a * m)) := by
  intro a ha
  obtain ⟨c, hc, h317⟩ := theorem_3_17
  refine ⟨c, hc, ?_⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq0 : (0 : ℝ) < q := by linarith
  set L := Real.logb 2 q with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hq0]; simpa using hq2
  have h2L : (2 : ℝ) ^ L = q := Real.rpow_logb (by norm_num) (by norm_num) hq0
  set β := L / 2 - 2 * a with hβ
  have hβpos : 0 < β := by linarith
  set κ := min β (L / 2) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < min β (L / 2) := lt_min hβpos (by linarith)
    linarith
  have hκβ : κ ≤ β := by
    have := min_le_left β (L / 2); have : 0 < min β (L / 2) := lt_min hβpos (by linarith); linarith
  have hκL : κ ≤ L / 4 := by
    have := min_le_right β (L / 2); linarith
  filter_upwards [hM κ hκpos, Filter.eventually_ge_atTop 8] with m hMm hm8
  intro t ht
  have hm8' : (8 : ℝ) ≤ m := by exact_mod_cast hm8
  set M := (((m / 2).choose ((d m - 1) / 2) : ℕ) : ℝ) with hMdef
  set Q := (q : ℝ) ^ ((m : ℝ) / 2) with hQ
  have hQ' : Q = (2 : ℝ) ^ (L * ((m : ℝ) / 2)) := by
    rw [hQ, Real.rpow_mul (by norm_num), h2L]
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hq0 _
  set γ := min ((2 : ℝ) ^ (-(a * m))) (1 / 2) with hγ
  have hγpos : 0 < γ := lt_min (by positivity) (by norm_num)
  have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hγle : γ ≤ (2 : ℝ) ^ (-(a * m)) := min_le_left _ _
  have hMγ : M ≤ γ ^ 2 * Q := by
    refine le_trans hMm ?_
    rcases min_cases ((2 : ℝ) ^ (-(a * m))) (1 / 2) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hγ, h, hQ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith
    · rw [hγ, h, hQ']
      have e : (1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (L * ((m : ℝ) / 2)) = (2 : ℝ) ^ (L * ((m : ℝ) / 2) - 2) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring
      rw [e]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
  have hkey : Real.sqrt (M / Q) ≤ γ := by
    rw [show γ = Real.sqrt (γ ^ 2) by rw [Real.sqrt_sq hγpos.le]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hQpos]; exact hMγ
  have := h317 q m (d m) (hd m) γ hγpos hγ1 t (by rw [if_pos hkey]; exact ht)
  exact le_trans this hγle
