-- Prove2me | solution 1 for Young.Hybrid.norm_H0_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:27.127967+00:00
-- url     : https://prove2.me/submissions/c111213b-da2e-49d5-a4b5-ac14fa33cfb3

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_72.hex_34.Thm_Young_Hybrid_norm_eulerFac_ge_prime
import Mathlib

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid































end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℂ} (hs : s.re ≤ 1 - δ) :
    ‖H0 M χs u s‖ ≤ ((1 - (2 : ℝ) ^ (-δ)) ^ #M.primeFactors) ⁻¹ ^ 2 := by
  have hLb : 0 < (1 - (2 : ℝ) ^ (-δ)) ^ #M.primeFactors := pow_pos (by
    have : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith) _
  unfold H0
  rw [norm_inv, norm_mul, inv_pow, sq]
  have b1 := norm_eulerFac_ge_prime M χs hδ (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
  have b2 := norm_eulerFac_ge_prime M χs⁻¹ hδ (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
  exact inv_anti₀ (mul_pos hLb hLb) (mul_le_mul b1 b2 hLb.le (norm_nonneg _))
