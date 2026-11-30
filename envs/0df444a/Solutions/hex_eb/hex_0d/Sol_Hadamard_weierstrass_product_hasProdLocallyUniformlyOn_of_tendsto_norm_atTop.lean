-- Prove2me | solution 1 for Hadamard.weierstrass_product_hasProdLocallyUniformlyOn_of_tendsto_norm_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:30:02.413345+00:00
-- url     : https://prove2.me/submissions/4b4521c0-e9cb-4553-a9cc-768711bb1d65

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_f3.hex_bf.Thm_Hadamard_weierstrass_E_continuous
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_94.hex_21.Thm_Hadamard_weierstrass_E_small_disk_norm_sub_one_le
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution
    (a : ℕ → ℂ) (p : ℕ → ℕ)
    (ha : Tendsto (fun n ↦ ‖a n‖) atTop atTop)
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun n ↦ (R / ‖a n‖) ^ (p n + 1))) :
    HasProdLocallyUniformlyOn (fun n z ↦ weierstrass_E (p n) (z / a n))
      (fun z ↦ ∏' n, weierstrass_E (p n) (z / a n)) (Set.univ : Set ℂ) := by
  classical
  refine hasProdLocallyUniformlyOn_of_forall_compact (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKsub hK
  -- Compact sets are bounded, hence contained in some closed ball.
  obtain ⟨R0, hKR0⟩ := (hK.isBounded.subset_closedBall (0 : ℂ))
  -- Use `R = max R0 1` to ensure `R > 0`.
  let R : ℝ := max R0 1
  have hRpos : 0 < R := by
    have : (0 : ℝ) < 1 := by norm_num
    exact lt_of_lt_of_le this (le_max_right R0 1)
  have hKnorm : ∀ z ∈ K, ‖z‖ ≤ R := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) R0 := hKR0 hz
    have hzR0 : ‖z‖ ≤ R0 := by
      have : dist z 0 ≤ R0 := by
        simpa [Metric.mem_closedBall] using hz'
      simpa [dist_eq_norm] using this
    exact le_trans hzR0 (le_max_left R0 1)
  -- Define a summable comparison series on `K`.
  let u : ℕ → ℝ := fun n ↦ 4 * (R / ‖a n‖) ^ (p n + 1)
  have hu : Summable u := by
    simpa [u] using (hsum R hRpos).mul_left (4 : ℝ)
  -- The basic estimate gives an eventual bound by `u` on `K`.
  have h_large : ∀ᶠ n in atTop, 2 * R ≤ ‖a n‖ := (Filter.tendsto_atTop.mp ha) (2 * R)
  have hbound :
      ∀ᶠ n in atTop, ∀ z ∈ K, ‖(weierstrass_E (p n) (z / a n) - 1 : ℂ)‖ ≤ u n := by
    filter_upwards [h_large] with n hn z hzK
    have hzR : ‖z‖ ≤ R := hKnorm z hzK
    have ha_pos : 0 < ‖a n‖ := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have : 0 < 2 * R := mul_pos h2pos hRpos
      exact lt_of_lt_of_le this hn
    have hzdiv_half : ‖z / a n‖ ≤ (1 / 2 : ℝ) := by
      have hRle : R ≤ (1 / 2 : ℝ) * ‖a n‖ := by linarith [hn]
      have hzle : ‖z‖ ≤ (1 / 2 : ℝ) * ‖a n‖ := le_trans hzR hRle
      have hzdiv : ‖z‖ / ‖a n‖ ≤ (1 / 2 : ℝ) := (div_le_iff₀ ha_pos).2 hzle
      simpa [norm_div] using hzdiv
    have hE :
        ‖(weierstrass_E (p n) (z / a n) - 1 : ℂ)‖ ≤ 4 * ‖z / a n‖ ^ (p n + 1) :=
      weierstrass_E_small_disk_norm_sub_one_le (h := p n) (z := z / a n) hzdiv_half
    have hdiv : ‖z / a n‖ ≤ R / ‖a n‖ := by
      have : ‖z‖ / ‖a n‖ ≤ R / ‖a n‖ :=
        div_le_div_of_nonneg_right hzR (norm_nonneg (a n))
      simpa [norm_div] using this
    have hpow : ‖z / a n‖ ^ (p n + 1) ≤ (R / ‖a n‖) ^ (p n + 1) :=
      pow_le_pow_left₀ (norm_nonneg (z / a n)) hdiv (p n + 1)
    have hmul :
        4 * ‖z / a n‖ ^ (p n + 1) ≤ 4 * (R / ‖a n‖) ^ (p n + 1) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (4 : ℝ))
    exact le_trans hE (by simpa [u] using hmul)
  -- Continuity of each `(z ↦ weierstrass_E (p n) (z / a n) - 1)` on `K`.
  have hcts :
      ∀ n, ContinuousOn (fun z : ℂ => (weierstrass_E (p n) (z / a n) - 1 : ℂ)) K := by
    intro n
    have hE : Continuous (fun z : ℂ => weierstrass_E (p n) (z / a n)) :=
      (weierstrass_E_continuous (p n)).comp (by fun_prop)
    exact (hE.sub continuous_const).continuousOn
  -- Apply the general theorem for products of the form `∏ (1 + gₙ z)`.
  have hprod :
      HasProdUniformlyOn
        (fun n z ↦ (1 : ℂ) + (weierstrass_E (p n) (z / a n) - 1))
        (fun z ↦ ∏' n, ((1 : ℂ) + (weierstrass_E (p n) (z / a n) - 1))) K := by
    simpa using
      (Summable.hasProdUniformlyOn_nat_one_add
        (α := ℂ) (R := ℂ) (K := K) hK (u := u) hu hbound hcts)
  -- Rewrite `1 + (E - 1) = E`.
  simpa using hprod
end Hadamard
