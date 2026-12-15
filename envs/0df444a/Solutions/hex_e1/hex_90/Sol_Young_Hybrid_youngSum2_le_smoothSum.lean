-- Prove2me | solution 1 for Young.Hybrid.youngSum2_le_smoothSum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:39.336922+00:00
-- url     : https://prove2.me/submissions/509534f2-9536-4534-a897-8f351edd0a1c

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
import Theorems.hex_c5.hex_98.Thm_Young_Hybrid_continuous_famG2
import Theorems.hex_99.hex_3b.Thm_Young_Hybrid_continuous_lam1
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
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

theorem smoothG_nonneg (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    0 ≤ smoothG w Q k T N α t := by
  unfold smoothG
  have := w.nonneg (|t| / T)
  refine mul_nonneg this (sum_nonneg fun q _ ↦ mul_nonneg (w.nonneg _)
    (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))

theorem smoothG_eq_zero (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) {t : ℝ}
    (ht : 2 * T ≤ |t|) : smoothG w Q k T N α t = 0 := by
  unfold smoothG
  have : w.w (|t| / T) = 0 := by
    by_contra h
    have := (w.supp _ h).2
    rw [div_lt_iff₀ hT] at this
    linarith
  rw [this, zero_mul]

theorem integrable_smoothG (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) :
    Integrable (smoothG w Q k T N α) := by
  refine (continuous_smoothG w Q k T N α).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  apply smoothG_eq_zero w hT α
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem one_le_div_totient {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) / (n.totient : ℝ) := by
  have h0 : 0 < n.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
  rw [le_div_iff₀ (by exact_mod_cast h0), one_mul]
  exact_mod_cast Nat.totient_le n

theorem moduliAll_subset_moduliW (Q : ℝ) : moduliAll Q ⊆ moduliW Q := by
  intro q hq
  unfold moduliAll at hq
  unfold moduliW
  rw [mem_filter, mem_Icc] at hq
  rw [mem_Icc]
  refine ⟨hq.1.1, hq.1.2.trans (Nat.floor_le_floor ?_)⟩
  have hQ1 : 1 ≤ Q := Nat.floor_pos.1 (by omega)
  linarith

open scoped Classical in
theorem famG2_le_smoothG (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ) {t : ℝ}
    (ht : t ∈ dyadic T) (hT : 0 < T) : famG2 Q k N α t ≤ smoothG w Q k T N α t := by
  unfold famG2 smoothG
  obtain ⟨ht1, ht2⟩ := ht
  have hw : 1 ≤ w.w (|t| / T) :=
    w.one_le _ (by rw [le_div_iff₀ hT]; linarith) (by rw [div_le_one hT]; exact ht2)
  have hS : 0 ≤ ∑ q ∈ moduliW Q, w.w (q / Q) *
      ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
        ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 :=
    sum_nonneg fun q _ ↦ mul_nonneg (w.nonneg _)
      (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  refine le_trans ?_ (le_mul_of_one_le_left hS hw)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (moduliAll_subset_moduliW Q)
    fun q _ _ ↦ mul_nonneg (w.nonneg _)
      (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
  refine sum_le_sum fun q hq ↦ ?_
  unfold moduliAll at hq
  rw [mem_filter, mem_Icc] at hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1.1
  have hQ : 0 < Q := by
    by_contra h
    push Not at h
    have := Nat.floor_eq_zero.2 (show Q < 1 by linarith)
    have := hq.1.2
    omega
  have hQq : (q : ℝ) ≤ Q := (Nat.cast_le.2 hq.1.2).trans (Nat.floor_le hQ.le)
  have hwq : 1 ≤ w.w (q / Q) :=
    w.one_le _ (by rw [le_div_iff₀ hQ]; linarith [hq.2]) (by rw [div_le_one hQ]; exact hQq)
  have hqk : q * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hS' : 0 ≤ ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 :=
    sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_left hS' hwq)
  exact sum_le_sum fun ψ _ ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_div_totient hqk)





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

/-- **`Δ₂ ≤ S`**: the sharp form is bounded by Young's smooth sum. -/
theorem solution (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) : youngSum2 Q k T N α ≤ smoothSum w Q k T N α := by
  unfold youngSum2 smoothSum
  have hmeas : MeasurableSet (dyadic T) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  calc ∫ t in dyadic T, famG2 Q k N α t ≤ ∫ t in dyadic T, smoothG w Q k T N α t :=
        setIntegral_mono_on (integrableOn_dyadic (continuous_famG2 _ _ _ _) T)
          (integrable_smoothG w hT α).integrableOn hmeas
          fun t ht ↦ famG2_le_smoothG w hk α ht hT
    _ ≤ ∫ t, smoothG w Q k T N α t :=
        setIntegral_le_integral (integrable_smoothG w hT α)
          (Filter.Eventually.of_forall fun t ↦ smoothG_nonneg w Q k T N α t)
