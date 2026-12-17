-- Prove2me | solution 1 for Young.Hybrid.integrable_smoothG
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:49.148532+00:00
-- url     : https://prove2.me/submissions/6f9e98ee-bc1d-4121-a35d-07e9aa8adfde

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_99.hex_3b.Thm_Young_Hybrid_continuous_lam1
import Mathlib

/-!
# The smoothed form of `Δ₂` (start of Young's Section 5.2)

Young majorizes `Δ₂` by the smooth sum

`S = ∫ w(|t|/T) ∑_q w(q/Q) ∑*_{ψ mod qk} (qk/φ(qk)) |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`,

with `w` smooth, `w ≥ 1` on `[1/2, 1]` and `w = 0` outside `(1/4, 2)`. A weight exists
(`exists_yWeight`, from Mathlib's smooth bump functions), and `youngSum2 ≤ smoothSum`
(`youngSum2_le_smoothSum`), so bounds for `S` give bounds for `Δ₂`.

We put `|t|` in `w(|t|/T)` so that both signs of `t` are covered, matching the dyadic range
`T/2 ≤ |t| ≤ T` of our norms.
-/

open Finset MeasureTheory

namespace Young.Hybrid













theorem continuous_smoothG (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (smoothG w Q k T N α) := by
  unfold smoothG
  refine (w.continuous.comp (continuous_abs.div_const T)).mul
    (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun ψ _ ↦ continuous_const.mul ?_))
  exact (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2



theorem smoothG_eq_zero (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) {t : ℝ}
    (ht : 2 * T ≤ |t|) : smoothG w Q k T N α t = 0 := by
  unfold smoothG
  have : w.w (|t| / T) = 0 := by
    by_contra h
    have := (w.supp _ h).2
    rw [div_lt_iff₀ hT] at this
    linarith
  rw [this, zero_mul]













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) :
    Integrable (smoothG w Q k T N α) := by
  refine (continuous_smoothG w Q k T N α).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  apply smoothG_eq_zero w hT α
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith
