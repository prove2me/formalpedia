-- Prove2me | solution 1 for Young.Hybrid.tendsto_integral_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:25.808498+00:00
-- url     : https://prove2.me/submissions/4516de79-d95c-4236-8303-0644b6dedd9f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_98.hex_e3.Def_Young_Hybrid_DualLimit
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_a4.hex_9c.Thm_Young_Hybrid_measurableSet_dyadic
import Mathlib

/-!
# From compactly supported coefficients to the dual bound (Theorem 1.5, stage E2)

`DualBound` asks for `Σ_x |Σ ∫_{dyadic T} β Λ|² ≤ D Σ ∫_{dyadic T} |β|²` for continuous `β`, while
the bilinear calculus works with continuous, compactly supported `β` (`SideSieve`).
`dualBound_of_sideSieve`: a side sieve on `dyadic T` gives the dual bound.
The proof multiplies `β` by continuous cutoffs `h_n`, supported in `dyadic T`, with
`h_n → 1_{dyadic T}` away from the four boundary points, and uses dominated convergence.
-/

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Young.Hybrid



theorem continuous_cutoff (T : ℝ) (n : ℕ) : Continuous (cutoff T n) := by
  unfold cutoff
  have ha : Continuous fun t : ℝ ↦ |t| := continuous_abs
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul (ha.sub continuous_const)).min
      (continuous_const.mul (continuous_const.sub ha))))

theorem cutoff_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ cutoff T n t := le_max_left _ _

theorem cutoff_le_one (T : ℝ) (n : ℕ) (t : ℝ) : cutoff T n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_zero {T : ℝ} (n : ℕ) {t : ℝ} (ht : t ∉ dyadic T) : cutoff T n t = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold cutoff
  refine max_eq_left ((min_le_right _ _).trans ?_)
  simp only [dyadic, Set.mem_setOf_eq, not_and_or, not_le] at ht
  rcases ht with h | h
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))



theorem tendsto_cutoff (T : ℝ) {t : ℝ} (h1 : |t| ≠ T / 2) (h2 : |t| ≠ T) :
    Tendsto (fun n ↦ cutoff T n t) atTop (𝓝 ((dyadic T).indicator 1 t)) := by
  by_cases ht : t ∈ dyadic T
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    obtain ⟨a, b⟩ := ht
    have ha : 0 < |t| - T / 2 := sub_pos.2 (lt_of_le_of_ne a (Ne.symm h1))
    have hb : 0 < T - |t| := sub_pos.2 (lt_of_le_of_ne b h2)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (lt_min ha hb)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hn' : (0 : ℝ) < n + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have key : ∀ x : ℝ, 1 / ((n₀ : ℝ) + 1) < x → 1 ≤ (n + 1) * x := by
      intro x hx
      have := mul_le_mul_of_nonneg_left (show 1 / ((n : ℝ) + 1) ≤ x by linarith) hn'.le
      rwa [mul_one_div_cancel hn'.ne'] at this
    unfold cutoff
    rw [min_eq_left (le_min (key _ (hn₀.trans_le (min_le_left _ _)))
      (key _ (hn₀.trans_le (min_le_right _ _)))), max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem ht]
    simp only [cutoff_eq_zero _ ht]
    exact tendsto_const_nhds

theorem ae_ne_boundary (T : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), |t| ≠ T / 2 ∧ |t| ≠ T := by
  have hc : ({T / 2, -(T / 2), T, -T} : Set ℝ).Countable := by
    simp only [Set.countable_insert, Set.countable_singleton]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases abs_eq_abs.1 (h.trans (abs_of_nonneg (by
      by_contra hT; push_neg at hT; have := abs_nonneg t; linarith)).symm) with h' | h'
    · exact ht.1 h'
    · exact ht.2.1 h'
  · rcases abs_eq_abs.1 (h.trans (abs_of_nonneg (by
      by_contra hT; push_neg at hT; have := abs_nonneg t; linarith)).symm) with h' | h'
    · exact ht.2.2.1 h'
    · exact ht.2.2.2 h'



variable {k : ℕ}



end Young.Hybrid



open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- Dominated convergence along the cutoffs, for a continuous `f`. -/
theorem solution (T : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun n ↦ ∫ t, f t * (cutoff T n t : ℂ) ^ m) atTop (𝓝 (∫ t in dyadic T, f t)) := by
  rw [← integral_indicator (measurableSet_dyadic T)]
  set B : Set ℝ := Set.Icc (-|T|) |T|
  have hsub : dyadic T ⊆ B := fun t ht ↦ abs_le.1 (ht.2.trans (le_abs_self T))
  refine tendsto_integral_of_dominated_convergence (B.indicator fun t ↦ ‖f t‖)
    (fun n ↦ (hf.mul ((Complex.continuous_ofReal.comp (continuous_cutoff T n)).pow m)).aestronglyMeasurable)
    ((hf.norm.integrableOn_Icc).integrable_indicator measurableSet_Icc) (fun n ↦ ?_) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ dyadic T
    · rw [Set.indicator_of_mem (hsub ht), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg T n t)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (cutoff_nonneg T n t) (cutoff_le_one T n t))
    · rw [cutoff_eq_zero n ht, Complex.ofReal_zero, zero_pow hm, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) t
  · filter_upwards [ae_ne_boundary T] with t ht
    have h := (((Complex.continuous_ofReal.tendsto _).comp (tendsto_cutoff T ht.1 ht.2)).pow
      m).const_mul (f t)
    have e : (dyadic T).indicator f t = f t * (((dyadic T).indicator 1 t : ℝ) : ℂ) ^ m := by
      by_cases ht : t ∈ dyadic T
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp [hm]
    rw [e]
    exact h
