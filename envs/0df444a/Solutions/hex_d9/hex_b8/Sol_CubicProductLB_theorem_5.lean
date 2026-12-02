-- Prove2me | solution 1 for CubicProductLB.theorem_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:38.456152+00:00
-- url     : https://prove2.me/submissions/b0e7a9dc-af06-4483-95eb-c23dd7d04da5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_e6.Def_CubicProductLB_ProductRep
import Definitions.hex_6c.hex_38.Def_CubicProductLB_CubicRep
import Definitions.hex_a9.hex_89.Def_CubicProductLB_minCost
import Theorems.hex_82.hex_9f.Thm_CubicProductLB_eq_355
import Theorems.hex_8e.hex_08.Thm_CubicProductLB_eq_360

section
namespace Q662.Dev.Thm5
open CubicProductLB

theorem key (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ∃ γ : ℝ, 1 < γ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ r : CubicRep p n, γ ^ n ≤ (r.cost : ℝ) ^ 2 := by
  obtain ⟨γ, hγ, N₀, h355⟩ := CubicProductLB.eq_355
  obtain ⟨hA, hB, hC, hD⟩ := CubicProductLB.eq_360 p hp h3
  obtain ⟨n₀, hn₀⟩ := hA N₀
  refine ⟨γ, hγ, max n₀ 3, fun n hn r => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hle, hlt⟩ := hB n hn3
  have hN := hn₀ n hn0
  generalize Nat.log 2 (n / 3) = d at hle hlt hN
  obtain ⟨r', hcost, -⟩ := hD (3 * 2 ^ d) n hle r
  have h1 := (h355 p hp h3 d hN r').1
  have h2 := (h355 p hp h3 d hN r').2
  have hc : (r'.cost : ℝ) ≤ (r.cost : ℝ) := by exact_mod_cast hcost
  have hpos : (0 : ℝ) ≤ r'.posCount := by positivity
  have hc2 : r'.posCount ≤ r'.cost := by exact_mod_cast h2
  have hγ0 : (0 : ℝ) < γ := by linarith
  have e1 : γ ^ n ≤ γ ^ (2 * (3 * 2 ^ d)) := pow_le_pow_right₀ hγ.le (by omega)
  have e2 : γ ^ (2 * (3 * 2 ^ d)) = (γ ^ (3 * 2 ^ d)) ^ 2 := by rw [← pow_mul, mul_comm]
  have e3 : γ ^ (3 * 2 ^ d) ≤ (r.cost : ℝ) := by
    calc γ ^ (3 * 2 ^ d) ≤ r'.posCount := h1
      _ ≤ r'.cost := by exact_mod_cast hc2
      _ ≤ r.cost := hc
  have e4 : 0 ≤ γ ^ (3 * 2 ^ d) := by positivity
  calc γ ^ n ≤ _ := e1
    _ = _ := e2
    _ ≤ (r.cost : ℝ) ^ 2 := pow_le_pow_left₀ e4 e3 2

theorem chk_theorem_5 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    (∃ γ : ℝ, 1 < γ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ r : CubicRep p n, γ ^ n ≤ (r.cost : ℝ) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ENNReal.ofReal ((2 : ℝ) ^ (c * (n : ℝ))) ≤ ((minCost 3 p n : ℕ∞) : ENNReal)) := by
  refine ⟨key p hp h3, ?_⟩
  obtain ⟨γ, hγ, n₁, h⟩ := key p hp h3
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hlog : 0 < Real.logb 2 γ := Real.logb_pos (by norm_num) hγ
  refine ⟨Real.logb 2 γ / 2, by positivity, n₁, fun n hn => ?_⟩
  unfold minCost
  set x : ℝ := (2 : ℝ) ^ (Real.logb 2 γ / 2 * (n : ℝ)) with hx
  have hle : ∀ r : ProductRep 3 p n, x ≤ (r.cost : ℝ) := by
    intro r
    have h1 := h n hn r
    have hpow : x = Real.sqrt (γ ^ n) := by
      rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]
      have : γ = (2 : ℝ) ^ (Real.logb 2 γ) := (Real.rpow_logb (by norm_num) (by norm_num) hγ0).symm
      conv_rhs => rw [this]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have hc : ((⌈x⌉₊ : ℕ) : ℕ∞) ≤ ⨅ r : ProductRep 3 p n, (r.cost : ℕ∞) := by
    refine le_iInf fun r => ?_
    exact_mod_cast Nat.ceil_le.mpr (hle r)
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (⌈x⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil x)
    _ = (((⌈x⌉₊ : ℕ) : ℕ∞) : ENNReal) := by simp
    _ ≤ _ := by exact_mod_cast hc

end Q662.Dev.Thm5
end

theorem solution : type_of% @Q662.Dev.Thm5.chk_theorem_5 := @Q662.Dev.Thm5.chk_theorem_5
